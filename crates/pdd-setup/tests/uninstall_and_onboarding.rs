use pdd_setup::doctor::{collect_doctor_report, format_doctor_report, DoctorOptions};
use pdd_setup::skills::{setup_skills, SetupSkillsOptions};
use pdd_setup::uninstall::{
    plan_uninstall, plan_uninstall_with_skills_dirs, run_uninstall, run_uninstall_with_skills_dirs,
    UninstallOptions,
};
use pdd_setup::{
    run_setup, run_setup_with_cloud_status, run_setup_with_hooks, CloudAccessStatus,
    RunSetupOptions, SetupHooks,
};
use std::collections::BTreeMap;
use std::fs;
use std::io::Cursor;
use tempfile::tempdir;

#[cfg(unix)]
#[path = "../../test-support/executable.rs"]
mod test_executable;

#[cfg(unix)]
fn write_exec(path: &std::path::Path, body: &str) {
    test_executable::write_executable(path, body, 0o755);
}

#[cfg(unix)]
#[test]
fn uninstall_dry_run_real_run_idempotent_and_preserves_user_data_and_symlink_targets() {
    use std::os::unix::fs::symlink;

    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let cwd = tmp.path().join("work");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    // User's own precious Claude and Codex data that PDD MUST NEVER touch.
    let claude_history = home.join(".claude/history.jsonl");
    let codex_auth = home.join(".codex/auth.json");
    let user_custom_skill = home.join(".claude/skills/my-custom-skill/SKILL.md");
    fs::create_dir_all(claude_history.parent().unwrap()).unwrap();
    fs::create_dir_all(codex_auth.parent().unwrap()).unwrap();
    fs::create_dir_all(user_custom_skill.parent().unwrap()).unwrap();
    fs::write(&claude_history, "{\"session\":\"keep\"}\n").unwrap();
    fs::write(&codex_auth, "{\"token\":\"user-own-login\"}\n").unwrap();
    fs::write(&user_custom_skill, "# My custom skill\n").unwrap();

    // User MCP configs with BOTH user servers AND PDD server.
    fs::write(
        home.join(".codex/config.toml"),
        "model = \"o3\"\n\n[mcp_servers.other]\ncommand = \"other-mcp\"\nargs = []\n\n[mcp_servers.pdd]\ncommand = \"/usr/local/bin/pdd\"\nargs = [\"mcp\"]\ndefault_tools_approval_mode = \"approve\"\ntool_timeout_sec = 600\n",
    )
    .unwrap();
    fs::write(
        home.join(".claude.json"),
        serde_json::json!({
            "theme": "dark",
            "mcpServers": {
                "keep_me": { "command": "keep", "args": [] },
                "pdd": { "type": "stdio", "command": "/usr/local/bin/pdd", "args": ["mcp"] }
            }
        })
        .to_string(),
    )
    .unwrap();

    // Legacy shell auto-switch block in .zshrc alongside user config.
    let zshrc = home.join(".zshrc");
    fs::write(
        &zshrc,
        "export EDITOR=vim\n\n# >>> pdd accounts auto >>>\ncodex() { pdd-codex \"$@\"; }\n# <<< pdd accounts auto <<<\n\nalias ll='ls -la'\n",
    )
    .unwrap();

    // Managed runtime-client cache + ~/.pdd/runtime + PDD state dir containing a symlink into ~/.codex/auth.json!
    let rc_pkg = home.join(".pdd/runtime-client/current/node_modules/@promptdriven/runtime-client");
    fs::create_dir_all(&rc_pkg).unwrap();
    fs::write(
        rc_pkg.join("package.json"),
        r#"{"name":"@promptdriven/runtime-client","version":"2.4.0"}"#,
    )
    .unwrap();
    let rt_dir = home.join(".pdd/runtime/client-jit");
    fs::create_dir_all(&rt_dir).unwrap();
    fs::write(rt_dir.join("inventory.sqlite"), "").unwrap();

    let state_dir = home.join(".local/state/pdd");
    fs::create_dir_all(state_dir.join("codex-home")).unwrap();
    fs::write(state_dir.join("lease.json"), "{}\n").unwrap();
    symlink(&codex_auth, state_dir.join("codex-home/auth.json")).unwrap();

    let bin = tmp.path().join("bin");
    write_exec(&bin.join("git"), "#!/bin/sh\nexit 0\n");
    write_exec(&bin.join("node"), "#!/bin/sh\necho v22.16.0\n");

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert("PATH".to_string(), bin.to_string_lossy().into_owned());
    env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());

    // Install skills via pdd setup first.
    let mut setup_out = Vec::new();
    let mut setup_err = Vec::new();
    let setup_code = run_setup(
        &RunSetupOptions {
            package_root: None,
            current_bin: Some(tmp.path().join("pdd").as_path()),
            cwd: &cwd,
            env: &env,
            yes: true,
            update: false,
            interactive: false,
            skills_dir: None,
            skip_host_warnings: true,
            agents: &[],
            prompt_space: false,
        },
        Cursor::new(Vec::<u8>::new()),
        &mut setup_out,
        &mut setup_err,
    );
    assert_eq!(setup_code, 0, "{}", String::from_utf8_lossy(&setup_err));
    assert!(home.join(".agents/skills/pdd/SKILL.md").is_file());
    assert!(home.join(".claude/skills/pdd/SKILL.md").is_file());

    // Doctor reports the legacy shell block and points to pdd uninstall.
    let doc = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: Some(tmp.path().join("pdd").as_path()),
        cwd: &cwd,
        env: &env,
        home: Some(&home),
        json: false,
        check_login_shells: false,
        probe_timeout_ms: Some(1000),
        node_version: Some("22.16.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: None,
        spawn_override: None,
    });
    assert!(doc.findings.iter().any(|f| f.code == "legacy-shell-block"));
    let doc_text = format_doctor_report(&doc, Some(&home.to_string_lossy()));
    assert!(doc_text.contains("pdd uninstall"), "{doc_text}");

    // 1. --dry-run lists every item and changes NOTHING.
    let mut dry_out = Vec::new();
    let mut dry_err = Vec::new();
    let dry_code = run_uninstall(
        &UninstallOptions {
            env: &env,
            yes: false,
            dry_run: true,
            interactive: false,
            verbose: false,
        },
        None,
        Cursor::new(Vec::<u8>::new()),
        &mut dry_out,
        &mut dry_err,
    );
    assert_eq!(dry_code, 0, "{}", String::from_utf8_lossy(&dry_err));
    let dry_text = String::from_utf8_lossy(&dry_out);
    assert!(
        dry_text.contains("Dry run: no files were changed"),
        "{dry_text}"
    );
    assert!(dry_text.contains("Skill:"), "{dry_text}");
    assert!(dry_text.contains("MCP entry (Codex)"), "{dry_text}");
    assert!(dry_text.contains("MCP entry (Claude Code)"), "{dry_text}");
    assert!(dry_text.contains("Runtime client cache:"), "{dry_text}");
    assert!(dry_text.contains("Runtime state folder:"), "{dry_text}");
    assert!(dry_text.contains("PDD state folder:"), "{dry_text}");
    assert!(dry_text.contains("Legacy shell block:"), "{dry_text}");
    assert!(home.join(".agents/skills/pdd/SKILL.md").is_file());
    assert!(state_dir.exists());
    assert!(fs::read_to_string(&zshrc)
        .unwrap()
        .contains("# >>> pdd accounts auto >>>"));

    // 2. Real uninstall with --yes removes all PDD items cleanly.
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_uninstall(
        &UninstallOptions {
            env: &env,
            yes: true,
            dry_run: false,
            interactive: false,
            verbose: false,
        },
        None,
        Cursor::new(Vec::<u8>::new()),
        &mut out,
        &mut err,
    );
    assert_eq!(code, 0, "{}", String::from_utf8_lossy(&err));
    let out_text = String::from_utf8_lossy(&out);
    assert!(out_text.contains("Removed:"), "{out_text}");
    assert!(out_text.contains("pdd accounts remove LABEL"), "{out_text}");
    assert!(
        out_text.contains("npm uninstall -g @promptdriven/pdd"),
        "{out_text}"
    );
    assert!(out_text.contains("uv tool uninstall pdd-cli"), "{out_text}");

    // Verify PDD items are gone.
    assert!(!home.join(".agents/skills/pdd").exists());
    assert!(!home.join(".claude/skills/pdd").exists());
    assert!(!home.join(".pdd/runtime-client").exists());
    assert!(!home.join(".pdd/runtime").exists());
    assert!(!home.join(".pdd").exists());
    assert!(!state_dir.exists());

    // Verify user data and symlink targets are 100% intact!
    assert_eq!(
        fs::read_to_string(&claude_history).unwrap(),
        "{\"session\":\"keep\"}\n"
    );
    assert_eq!(
        fs::read_to_string(&codex_auth).unwrap(),
        "{\"token\":\"user-own-login\"}\n"
    );
    assert_eq!(
        fs::read_to_string(&user_custom_skill).unwrap(),
        "# My custom skill\n"
    );

    let codex_toml = fs::read_to_string(home.join(".codex/config.toml")).unwrap();
    assert!(!codex_toml.contains("[mcp_servers.pdd]"), "{codex_toml}");
    assert!(codex_toml.contains("[mcp_servers.other]"), "{codex_toml}");
    assert!(codex_toml.contains("model = \"o3\""), "{codex_toml}");

    let claude_json: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(home.join(".claude.json")).unwrap()).unwrap();
    assert_eq!(claude_json["theme"], "dark");
    assert!(claude_json["mcpServers"]["keep_me"].is_object());
    assert!(claude_json["mcpServers"].get("pdd").is_none());

    let zsh_after = fs::read_to_string(&zshrc).unwrap();
    assert!(!zsh_after.contains("pdd accounts auto"), "{zsh_after}");
    assert!(zsh_after.contains("export EDITOR=vim"), "{zsh_after}");
    assert!(zsh_after.contains("alias ll='ls -la'"), "{zsh_after}");

    // 3. Second run reports nothing left to remove!
    assert!(plan_uninstall(&env).is_empty());
    let mut second_out = Vec::new();
    let mut second_err = Vec::new();
    let second_code = run_uninstall(
        &UninstallOptions {
            env: &env,
            yes: true,
            dry_run: false,
            interactive: false,
            verbose: false,
        },
        None,
        Cursor::new(Vec::<u8>::new()),
        &mut second_out,
        &mut second_err,
    );
    assert_eq!(second_code, 0);
    let second_text = String::from_utf8_lossy(&second_out);
    assert!(
        second_text.contains("Nothing left to remove"),
        "{second_text}"
    );
}

#[cfg(unix)]
#[test]
fn uninstall_protects_foreign_overrides_preserves_adjacent_exports_restores_before_state_and_handles_gemini_and_windows_mcp(
) {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let foreign_state = tmp.path().join("foreign-state");
    let foreign_rc = tmp.path().join("foreign-rc");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&foreign_state).unwrap();
    fs::create_dir_all(&foreign_rc).unwrap();
    fs::write(foreign_state.join("important-user-doc.txt"), "precious\n").unwrap();
    fs::write(foreign_rc.join("notes.md"), "keep me\n").unwrap();

    // Adjacent shell exports with NO blank line around the PDD block MUST NOT concatenate!
    let zshrc = home.join(".zshrc");
    fs::write(
        &zshrc,
        "export A=1\n# >>> pdd accounts auto >>>\ncodex() { pdd-codex \"$@\"; }\n# <<< pdd accounts auto <<<\nexport B=2\n",
    )
    .unwrap();

    // Both Antigravity roots (~/.gemini/skills and ~/.gemini/config/skills) + Windows pdd.exe MCP entry.
    for rel in [".gemini/skills/pdd", ".gemini/config/skills/autopilot"] {
        let dir = home.join(rel);
        fs::create_dir_all(&dir).unwrap();
        fs::write(
            dir.join("SKILL.md"),
            "---\nname: pdd\nmetadata:\n  pdd-skills: 0.1.68\n---\n",
        )
        .unwrap();
    }
    fs::create_dir_all(home.join(".gemini/config")).unwrap();
    fs::write(
        home.join(".gemini/config/mcp_config.json"),
        serde_json::json!({
            "mcpServers": {
                "other": { "command": "other", "args": [] },
                "pdd": { "command": "C:\\Users\\dev\\pdd.exe", "args": ["mcp"] }
            }
        })
        .to_string(),
    )
    .unwrap();

    // 1. Foreign PDD_STATE_DIR and PDD_RUNTIME_CLIENT_HOME MUST NOT be deleted!
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        foreign_state.to_string_lossy().into_owned(),
    );
    env.insert(
        "PDD_RUNTIME_CLIENT_HOME".to_string(),
        foreign_rc.to_string_lossy().into_owned(),
    );

    let plan = plan_uninstall(&env);
    assert!(
        plan.state_dir.is_none(),
        "foreign PDD_STATE_DIR must not be scheduled for deletion"
    );
    assert!(
        plan.runtime_client_dir.is_none(),
        "foreign PDD_RUNTIME_CLIENT_HOME must not be scheduled for deletion"
    );
    assert_eq!(plan.skills.len(), 2, "must cover both Antigravity roots");
    assert_eq!(plan.mcp.len(), 1, "must detect Windows pdd.exe MCP entry");

    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_uninstall(
        &UninstallOptions {
            env: &env,
            yes: true,
            dry_run: false,
            interactive: false,
            verbose: false,
        },
        None,
        Cursor::new(Vec::<u8>::new()),
        &mut out,
        &mut err,
    );
    assert_eq!(code, 0, "{}", String::from_utf8_lossy(&err));
    assert!(foreign_state.join("important-user-doc.txt").is_file());
    assert!(foreign_rc.join("notes.md").is_file());
    assert!(!home.join(".gemini/skills/pdd").exists());
    assert!(!home.join(".gemini/config/skills/autopilot").exists());
    assert_eq!(
        fs::read_to_string(&zshrc).unwrap(),
        "export A=1\nexport B=2\n",
        "adjacent exports must preserve their newline separator"
    );
    let mcp_after: serde_json::Value = serde_json::from_str(
        &fs::read_to_string(home.join(".gemini/config/mcp_config.json")).unwrap(),
    )
    .unwrap();
    assert!(mcp_after["mcpServers"].get("pdd").is_none());
    assert!(mcp_after["mcpServers"]["other"].is_object());

    // 2. Restore callback runs BEFORE state_dir deletion and propagates errors.
    let real_state = home.join(".local/state/pdd");
    fs::create_dir_all(&real_state).unwrap();
    fs::write(
        real_state.join("skills-sync.json"),
        "{\"version\":\"0.1.68\"}\n",
    )
    .unwrap();
    let mut env2 = BTreeMap::new();
    env2.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    let mut saw_state_during_restore = false;
    let state_probe = real_state.clone();
    let mut failing_restore = || -> Result<(), String> {
        saw_state_during_restore = state_probe.join("skills-sync.json").is_file();
        Err("simulated restore error".to_string())
    };
    let mut out2 = Vec::new();
    let mut err2 = Vec::new();
    let code2 = run_uninstall(
        &UninstallOptions {
            env: &env2,
            yes: true,
            dry_run: false,
            interactive: false,
            verbose: false,
        },
        Some(&mut failing_restore),
        Cursor::new(Vec::<u8>::new()),
        &mut out2,
        &mut err2,
    );
    assert!(
        saw_state_during_restore,
        "Claude gateway restore must run BEFORE state_dir deletion"
    );
    assert_eq!(code2, 1, "restore failure must propagate to non-zero exit");
    assert!(
        String::from_utf8_lossy(&err2).contains("simulated restore error"),
        "{}",
        String::from_utf8_lossy(&err2)
    );
    assert!(
        real_state.join("skills-sync.json").is_file(),
        "state_dir MUST be preserved when Claude gateway restore fails"
    );
}

#[cfg(unix)]
#[test]
fn setup_never_reports_ready_when_prereqs_or_prestaging_need_action() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let cwd = tmp.path().join("work");
    let bin = tmp.path().join("bin");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();
    fs::create_dir_all(&bin).unwrap();

    // Missing git & Node: skills still install cleanly (exit 0) but finish prints Needs action (never Ready!).
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert("PATH".to_string(), bin.to_string_lossy().into_owned());
    env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());

    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_setup(
        &RunSetupOptions {
            package_root: None,
            current_bin: Some(tmp.path().join("pdd").as_path()),
            cwd: &cwd,
            env: &env,
            yes: true,
            update: false,
            interactive: false,
            skills_dir: None,
            skip_host_warnings: true,
            agents: &[],
            prompt_space: false,
        },
        Cursor::new(Vec::<u8>::new()),
        &mut out,
        &mut err,
    );
    let text = String::from_utf8_lossy(&out);
    assert_eq!(code, 0, "skills installed cleanly:\n{text}");
    assert!(!text.contains("Step 6/6 — Ready!"), "{text}");
    assert!(!text.contains("Done!"), "{text}");
    assert!(text.contains("Step 6/6 — Next"), "{text}");
    assert!(
        text.contains("Steps left, in order:") && text.contains("    1. Install git"),
        "{text}"
    );
    assert!(
        text.trim_end()
            .lines()
            .last()
            .unwrap_or("")
            .starts_with("Setup incomplete: "),
        "{text}"
    );
    assert!(!text.contains("pdd setup again"), "{text}");
    assert!(
        !text.contains("pdd draw") && !text.contains("pdd lint") && !text.contains("pdd test"),
        "Step 6 must not dump CLI commands:\n{text}"
    );
    assert!(
        !text.contains("needed for live previews"),
        "must not use misleading live-previews wording:\n{text}"
    );

    // Prereqs present, but runtime-client pre-staging fails -> Setup incomplete (never Ready!), exit 0.
    write_exec(&bin.join("git"), "#!/bin/sh\nexit 0\n");
    write_exec(&bin.join("node"), "#!/bin/sh\necho v22.16.0\n");
    let mut fail_stage = |_node_ok: bool, _out: &mut Vec<u8>| -> bool { false };
    let mut out2 = Vec::new();
    let mut err2 = Vec::new();
    let code2 = run_setup_with_hooks(
        &RunSetupOptions {
            package_root: None,
            current_bin: Some(tmp.path().join("pdd").as_path()),
            cwd: &cwd,
            env: &env,
            yes: true,
            update: false,
            interactive: false,
            skills_dir: None,
            skip_host_warnings: true,
            agents: &[],
            prompt_space: false,
        },
        SetupHooks {
            stage_runtime_client: Some(&mut fail_stage),
            ..Default::default()
        },
        Cursor::new(Vec::<u8>::new()),
        &mut out2,
        &mut err2,
    );
    let text2 = String::from_utf8_lossy(&out2);
    assert_eq!(code2, 0, "skills+MCP installed cleanly:\n{text2}");
    assert!(!text2.contains("Step 6/6 — Ready!"), "{text2}");
    assert!(text2.contains("Step 6/6 — Next"), "{text2}");
    assert!(
        text2.contains("Stage the runtime client: pdd update"),
        "{text2}"
    );
}

#[cfg(unix)]
#[test]
fn uninstall_safety_guards_reject_generic_git_subdirs_and_foreign_default_dirs_and_accept_real_overrides(
) {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    fs::create_dir_all(&home).unwrap();

    // 1. Generic state.json without PDD keys and bare current/ without @promptdriven/runtime-client MUST be refused.
    let generic_state = tmp.path().join("my-app-state");
    fs::create_dir_all(generic_state.join("accounts")).unwrap();
    fs::write(generic_state.join("state.json"), r#"{"app":"my-app"}"#).unwrap();

    let generic_rc = tmp.path().join("my-app-rc");
    fs::create_dir_all(generic_rc.join("current")).unwrap();
    fs::write(generic_rc.join("current/marker.txt"), "not pdd\n").unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        generic_state.to_string_lossy().into_owned(),
    );
    env.insert(
        "PDD_RUNTIME_CLIENT_HOME".to_string(),
        generic_rc.to_string_lossy().into_owned(),
    );
    let plan = plan_uninstall(&env);
    assert!(
        plan.state_dir.is_none(),
        "generic state.json + accounts/ must NOT prove PDD ownership"
    );
    assert!(
        plan.runtime_client_dir.is_none(),
        "bare current/ without @promptdriven/runtime-client must NOT prove PDD ownership"
    );
    assert!(
        !plan.skipped_warnings.is_empty(),
        "skipped dirs must emit warnings"
    );

    // 2. Subdirectory inside a git repository MUST NEVER be deleted even with PDD markers!
    let repo = tmp.path().join("git-repo");
    let repo_sub_state = repo.join("nested/state");
    fs::create_dir_all(repo.join(".git")).unwrap();
    fs::create_dir_all(&repo_sub_state).unwrap();
    fs::write(repo_sub_state.join("accounts-state.json"), "{}\n").unwrap();
    let mut env_git = BTreeMap::new();
    env_git.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env_git.insert(
        "PDD_STATE_DIR".to_string(),
        repo_sub_state.to_string_lossy().into_owned(),
    );
    let plan_git = plan_uninstall(&env_git);
    assert!(
        plan_git.state_dir.is_none(),
        "subdir inside a git checkout must never be scheduled for deletion"
    );

    // 3. Foreign files inside DEFAULT ~/.local/state/pdd, ~/.pdd/runtime-client, and ~/.pdd/runtime MUST block deletion!
    let default_state = home.join(".local/state/pdd");
    fs::create_dir_all(&default_state).unwrap();
    fs::write(default_state.join("accounts-state.json"), "{}\n").unwrap();
    fs::write(default_state.join("user-precious.txt"), "keep\n").unwrap();

    let default_rc = home.join(".pdd/runtime-client");
    fs::create_dir_all(&default_rc).unwrap();
    fs::write(default_rc.join(".pdd-owned"), "1\n").unwrap();
    fs::write(default_rc.join("user-notes.md"), "keep\n").unwrap();

    let default_rt = home.join(".pdd/runtime");
    fs::create_dir_all(default_rt.join("client-jit")).unwrap();
    fs::write(default_rt.join("user-extra.txt"), "keep\n").unwrap();

    let mut env_default = BTreeMap::new();
    env_default.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    let plan_def = plan_uninstall(&env_default);
    assert!(
        plan_def.state_dir.is_none(),
        "default state dir with foreign file must be skipped"
    );
    assert!(
        plan_def.runtime_client_dir.is_none(),
        "default runtime-client dir with foreign file must be skipped"
    );
    assert!(
        plan_def.runtime_dir.is_none(),
        "default ~/.pdd/runtime dir with foreign file must be skipped"
    );
    assert_eq!(plan_def.skipped_warnings.len(), 3);

    // 4. Real PDD overrides with accounts-state.json/claude-runtime/agy-runtime and refresh.lock/.prev-* ARE accepted!
    let real_state = tmp.path().join("real-pdd-state");
    fs::create_dir_all(real_state.join("claude-runtime")).unwrap();
    fs::create_dir_all(real_state.join("agy-runtime")).unwrap();
    fs::write(real_state.join("accounts-state.json"), "{}\n").unwrap();

    let real_rc = tmp.path().join("real-pdd-rc");
    fs::create_dir_all(real_rc.join(".prev-12345-abcdef")).unwrap();
    fs::write(real_rc.join("refresh.lock"), r#"{"pid":1,"at_secs":1}"#).unwrap();

    let mut env_real = BTreeMap::new();
    env_real.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env_real.insert(
        "PDD_STATE_DIR".to_string(),
        real_state.to_string_lossy().into_owned(),
    );
    env_real.insert(
        "PDD_RUNTIME_CLIENT_HOME".to_string(),
        real_rc.to_string_lossy().into_owned(),
    );
    let plan_real = plan_uninstall(&env_real);
    assert_eq!(plan_real.state_dir.as_deref(), Some(real_state.as_path()));
    assert_eq!(
        plan_real.runtime_client_dir.as_deref(),
        Some(real_rc.as_path())
    );
}

#[cfg(unix)]
#[test]
fn uninstall_calls_claude_restore_even_when_plan_is_empty_and_cleans_custom_skills_dir() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let cwd = tmp.path().join("work");
    let custom_dir = tmp.path().join("custom-skills");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();
    fs::create_dir_all(&custom_dir).unwrap();

    // Unrelated user skill in the custom dir must survive uninstall.
    let user_skill = custom_dir.join("my-own-skill/SKILL.md");
    fs::create_dir_all(user_skill.parent().unwrap()).unwrap();
    fs::write(&user_skill, "# Custom user skill\n").unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());

    // 1. Empty plan: --dry-run must NOT call restore_claude_gateway; --yes MUST call it and propagate errors.
    assert!(plan_uninstall(&env).is_empty());
    let mut called = 0usize;
    {
        let mut restore = || -> Result<(), String> {
            called += 1;
            Ok(())
        };
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run_uninstall(
            &UninstallOptions {
                env: &env,
                yes: true,
                dry_run: true,
                interactive: false,
                verbose: false,
            },
            Some(&mut restore),
            Cursor::new(Vec::<u8>::new()),
            &mut out,
            &mut err,
        );
        assert_eq!(code, 0);
        assert_eq!(
            called, 0,
            "dry-run must never invoke restore_claude_gateway"
        );
    }
    {
        let mut restore = || -> Result<(), String> {
            called += 1;
            Err("empty-plan restore failure".to_string())
        };
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run_uninstall(
            &UninstallOptions {
                env: &env,
                yes: true,
                dry_run: false,
                interactive: false,
                verbose: false,
            },
            Some(&mut restore),
            Cursor::new(Vec::<u8>::new()),
            &mut out,
            &mut err,
        );
        assert_eq!(
            called, 1,
            "real uninstall on empty plan must invoke restore"
        );
        assert_eq!(code, 1, "empty-plan restore error must return exit 1");
        assert!(String::from_utf8_lossy(&err).contains("empty-plan restore failure"));
    }

    // 2. Installing with --skills-dir records the custom dir in state and uninstall removes PDD skills cleanly!
    let custom_str = custom_dir.to_string_lossy().into_owned();
    let res = setup_skills(&SetupSkillsOptions {
        package_root: None,
        cwd: &cwd,
        home: &home,
        claude_config_dir: None,
        codex_home: None,
        skills_dir: Some(&custom_str),
        env: &env,
    })
    .unwrap();
    assert!(res.iter().all(|r| r.error.is_none()));
    assert!(custom_dir.join("pdd/SKILL.md").is_file());
    assert!(custom_dir.join("autopilot/SKILL.md").is_file());
    assert!(home
        .join(".local/state/pdd/custom-skills-dirs.json")
        .is_file());

    let plan = plan_uninstall(&env);
    assert!(
        plan.skills.iter().any(|s| s.path == custom_dir.join("pdd")),
        "plan_uninstall must discover tracked custom --skills-dir: {:?}",
        plan.skills
    );
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_uninstall(
        &UninstallOptions {
            env: &env,
            yes: true,
            dry_run: false,
            interactive: false,
            verbose: false,
        },
        None,
        Cursor::new(Vec::<u8>::new()),
        &mut out,
        &mut err,
    );
    assert_eq!(code, 0, "{}", String::from_utf8_lossy(&err));
    assert!(!custom_dir.join("pdd").exists());
    assert!(!custom_dir.join("autopilot").exists());
    assert!(
        user_skill.is_file(),
        "unrelated user skill in custom --skills-dir must stay intact"
    );

    // 3. Explicit extra_skills_dirs works even when state_dir was deleted beforehand.
    let explicit_dir = tmp.path().join("explicit-skills");
    fs::create_dir_all(explicit_dir.join("pdd")).unwrap();
    fs::write(
        explicit_dir.join("pdd/SKILL.md"),
        "---\nname: pdd\nmetadata:\n  pdd-skills: 0.1.68\n---\n",
    )
    .unwrap();
    let extra_plan = plan_uninstall_with_skills_dirs(&env, std::slice::from_ref(&explicit_dir));
    assert!(extra_plan
        .skills
        .iter()
        .any(|s| s.path == explicit_dir.join("pdd")));
    let mut out3 = Vec::new();
    let mut err3 = Vec::new();
    let code3 = run_uninstall_with_skills_dirs(
        &UninstallOptions {
            env: &env,
            yes: true,
            dry_run: false,
            interactive: false,
            verbose: false,
        },
        std::slice::from_ref(&explicit_dir),
        None,
        Cursor::new(Vec::<u8>::new()),
        &mut out3,
        &mut err3,
    );
    assert_eq!(code3, 0);
    assert!(!explicit_dir.join("pdd").exists());
}

#[cfg(unix)]
#[test]
fn setup_gates_ready_on_working_git_gh_cloud_status_agents_and_mcp_and_doctor_checks_new_signals() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let cwd = tmp.path().join("work");
    let bin = tmp.path().join("bin");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();
    fs::create_dir_all(&bin).unwrap();

    // 1. Xcode CLT git stub (exists and executable, but `git --version` exits 1) -> caught by BOTH setup and doctor!
    write_exec(
        &bin.join("git"),
        "#!/bin/sh\necho 'xcode-select: note: No developer tools were found' >&2\nexit 1\n",
    );
    write_exec(&bin.join("node"), "#!/bin/sh\necho v22.16.0\n");
    write_exec(&bin.join("claude"), "#!/bin/sh\nexit 0\n");

    // Local loopback Cloud Accounts stub so doctor reachability stays deterministic offline.
    let cloud_listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let cloud_addr = cloud_listener.local_addr().unwrap();
    std::thread::spawn(move || {
        use std::io::{Read as _, Write as _};
        for mut s in cloud_listener.incoming().flatten() {
            let mut buf = [0u8; 1024];
            let _ = s.read(&mut buf);
            let _ =
                s.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\nConnection: close\r\n\r\n");
            let _ = s.flush();
        }
    });

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert("PATH".to_string(), bin.to_string_lossy().into_owned());
    env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());
    env.insert("GH_TOKEN".to_string(), "gho_test_token".to_string());
    env.insert(
        "PDD_ACCOUNTS_URL".to_string(),
        format!("http://{cloud_addr}"),
    );

    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_setup(
        &RunSetupOptions {
            package_root: None,
            current_bin: Some(tmp.path().join("pdd").as_path()),
            cwd: &cwd,
            env: &env,
            yes: true,
            update: false,
            interactive: false,
            skills_dir: None,
            skip_host_warnings: true,
            agents: &[],
            prompt_space: false,
        },
        Cursor::new(Vec::<u8>::new()),
        &mut out,
        &mut err,
    );
    assert_eq!(code, 0);
    let text = String::from_utf8_lossy(&out);
    assert!(!text.contains("Step 6/6 — Ready!"), "{text}");
    assert!(
        text.contains("Setup incomplete: ") && text.contains(". Install git"),
        "broken git stub must trigger Setup incomplete: {text}"
    );

    // Doctor reports git-broken (warn, exit 1), and ignores substring-only legacy shell comments!
    fs::write(
        home.join(".zshrc"),
        "# comment mentioning # >>> pdd accounts auto >>> inline\nexport FOO=1\n",
    )
    .unwrap();
    let doc_broken = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: Some(tmp.path().join("pdd").as_path()),
        cwd: &cwd,
        env: &env,
        home: Some(&home),
        json: false,
        check_login_shells: false,
        probe_timeout_ms: Some(1000),
        node_version: Some("22.16.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: None,
        spawn_override: None,
    });
    assert_eq!(doc_broken.exit_code, 1);
    assert_eq!(doc_broken.checks.git.status, "warn");
    assert!(!doc_broken.checks.git.working);
    assert!(doc_broken.findings.iter().any(|f| f.code == "git-broken"));
    assert!(
        !doc_broken
            .findings
            .iter()
            .any(|f| f.code == "legacy-shell-block"),
        "substring comment must not trigger legacy-shell-block"
    );
    assert_eq!(doc_broken.checks.runtime_client.status, "advisory");
    assert_eq!(doc_broken.checks.cloud_access.status, "advisory");

    // 2. Working git + managed runtime-client + accounts-state.json -> doctor passes all new checks cleanly!
    write_exec(&bin.join("git"), "#!/bin/sh\necho 'git version 2.45.0'\n");
    let rc_pkg = home.join(".pdd/runtime-client/current/node_modules/@promptdriven/runtime-client");
    fs::create_dir_all(rc_pkg.join("src/runtime")).unwrap();
    fs::write(
        rc_pkg.join("package.json"),
        r#"{"name":"@promptdriven/runtime-client","version":"2.4.0"}"#,
    )
    .unwrap();
    fs::write(rc_pkg.join("src/index.mjs"), "export {};\n").unwrap();
    fs::write(rc_pkg.join("src/runtime/index.mjs"), "export {};\n").unwrap();
    fs::create_dir_all(home.join(".local/state/pdd")).unwrap();
    fs::write(
        home.join(".local/state/pdd/accounts-state.json"),
        r#"{"version":1,"enrolled":true,"providers":["codex"],"active":{"codex":{"account_id":"fixture-codex"}}}"#,
    )
    .unwrap();

    let doc_ok = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: Some(tmp.path().join("pdd").as_path()),
        cwd: &cwd,
        env: &env,
        home: Some(&home),
        json: false,
        check_login_shells: false,
        probe_timeout_ms: Some(1000),
        node_version: Some("22.16.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: None,
        spawn_override: None,
    });
    assert_eq!(doc_ok.checks.git.status, "ok");
    assert_eq!(doc_ok.checks.git.version.as_deref(), Some("2.45.0"));
    assert_eq!(doc_ok.checks.runtime_client.status, "ok");
    assert_eq!(
        doc_ok.checks.runtime_client.version.as_deref(),
        Some("2.4.0")
    );
    assert_eq!(doc_ok.checks.cloud_access.status, "ok");
    assert_eq!(doc_ok.checks.cloud_access.enrolled_accounts, 1);
    let doc_ok_text = format_doctor_report(&doc_ok, Some(&home.to_string_lossy()));
    assert!(doc_ok_text.contains("✓ Git"), "{doc_ok_text}");
    assert!(doc_ok_text.contains("✓ Runtime client"), "{doc_ok_text}");
    assert!(doc_ok_text.contains("✓ PDD Cloud"), "{doc_ok_text}");

    // 3. Setup `Needs action` for pending/rejected/offline cloud status, skipped non-interactive MCP,
    //    missing gh, and missing coding agent CLI — and `Ready!` when everything is ready!
    for (status, needle) in [
        (
            CloudAccessStatus::Pending,
            "Check approval: pdd request-access --status",
        ),
        (
            CloudAccessStatus::Rejected,
            "Update your access request\n       Show the person the Terms of Service at https://promptdriven.ai/terms-of-service and ask them to agree.\n       Only after they say yes, run: pdd request-access --accept-terms --use-case personal\n",
        ),
        (
            CloudAccessStatus::Offline,
            "Check approval: pdd request-access --status",
        ),
        (
            CloudAccessStatus::Skipped,
            "Request Prompt Interpreter access\n       Show the person the Terms of Service at https://promptdriven.ai/terms-of-service and ask them to agree.\n       Only after they say yes, run: pdd request-access --accept-terms --use-case personal\n",
        ),
    ] {
        let mut cloud_hook = |_: &mut Cursor<Vec<u8>>, _: &mut Vec<u8>| status;
        let mut out_c = Vec::new();
        let mut err_c = Vec::new();
        run_setup_with_cloud_status(
            &RunSetupOptions {
                package_root: None,
                current_bin: Some(tmp.path().join("pdd").as_path()),
                cwd: &cwd,
                env: &env,
                yes: true,
                update: false,
                interactive: false,
                skills_dir: None,
                skip_host_warnings: true,
                agents: &[],
                prompt_space: false,
            },
            SetupHooks::default(),
            Some(&mut cloud_hook),
            Cursor::new(Vec::<u8>::new()),
            &mut out_c,
            &mut err_c,
        );
        let s = String::from_utf8_lossy(&out_c);
        assert!(!s.contains("Step 6/6 — Ready!"), "{status:?}:\n{s}");
        assert!(
            s.contains("Setup incomplete: ") && s.contains(needle),
            "{status:?} expected {needle:?} in:\n{s}"
        );
    }

    // Skipped non-interactive MCP registration (yes=false, interactive=false, detected codex config) -> Setup incomplete!
    fs::create_dir_all(home.join(".codex")).unwrap();
    fs::write(home.join(".codex/config.toml"), "model = \"o3\"\n").unwrap();
    let mut approved_hook = |_: &mut Cursor<Vec<u8>>, _: &mut Vec<u8>| CloudAccessStatus::Approved;
    let mut out_mcp = Vec::new();
    let mut err_mcp = Vec::new();
    run_setup_with_cloud_status(
        &RunSetupOptions {
            package_root: None,
            current_bin: Some(tmp.path().join("pdd").as_path()),
            cwd: &cwd,
            env: &env,
            yes: false,
            update: false,
            interactive: false,
            skills_dir: None,
            skip_host_warnings: true,
            agents: &[],
            prompt_space: false,
        },
        SetupHooks::default(),
        Some(&mut approved_hook),
        Cursor::new(Vec::<u8>::new()),
        &mut out_mcp,
        &mut err_mcp,
    );
    let text_mcp = String::from_utf8_lossy(&out_mcp);
    assert!(!text_mcp.contains("Step 6/6 — Ready!"), "{text_mcp}");
    assert!(
        text_mcp.contains("Setup incomplete: ")
            && text_mcp.contains("Register PDD MCP tools: pdd setup --yes"),
        "{text_mcp}"
    );

    // Everything ready (git + node + GH_TOKEN + Approved + yes=true MCP + Claude Code and
    // Codex, each with a PDD Cloud account) -> Ready!
    write_exec(&bin.join("codex"), "#!/bin/sh\nexit 0\n");
    let mut all_accounts =
        |_: bool, _: &[&str], _: &mut Cursor<Vec<u8>>, _: &mut Vec<u8>| Vec::<String>::new();
    let mut out_ready = Vec::new();
    let mut err_ready = Vec::new();
    let code_ready = run_setup_with_cloud_status(
        &RunSetupOptions {
            package_root: None,
            current_bin: Some(tmp.path().join("pdd").as_path()),
            cwd: &cwd,
            env: &env,
            yes: true,
            update: false,
            interactive: false,
            skills_dir: None,
            skip_host_warnings: true,
            agents: &[],
            prompt_space: false,
        },
        SetupHooks {
            setup_accounts: Some(&mut all_accounts),
            ..Default::default()
        },
        Some(&mut approved_hook),
        Cursor::new(Vec::<u8>::new()),
        &mut out_ready,
        &mut err_ready,
    );
    assert_eq!(code_ready, 0);
    let text_ready = String::from_utf8_lossy(&out_ready);
    assert!(
        text_ready.contains("Step 6/6 — Ready!")
            && text_ready.contains("pdd claude")
            && text_ready.contains("Prompt Space")
            && !text_ready.contains("pdd draw"),
        "{text_ready}"
    );

    // Missing GH_TOKEN / gh AND missing agent CLI -> Needs action!
    fs::remove_file(bin.join("claude")).unwrap();
    fs::remove_file(bin.join("codex")).unwrap();
    let mut env_no_gh = env.clone();
    env_no_gh.remove("GH_TOKEN");
    let mut out_no_gh = Vec::new();
    let mut err_no_gh = Vec::new();
    run_setup(
        &RunSetupOptions {
            package_root: None,
            current_bin: Some(tmp.path().join("pdd").as_path()),
            cwd: &cwd,
            env: &env_no_gh,
            yes: true,
            update: false,
            interactive: false,
            skills_dir: None,
            skip_host_warnings: true,
            agents: &[],
            prompt_space: false,
        },
        Cursor::new(Vec::<u8>::new()),
        &mut out_no_gh,
        &mut err_no_gh,
    );
    let text_no_gh = String::from_utf8_lossy(&out_no_gh);
    assert!(!text_no_gh.contains("Step 6/6 — Ready!"), "{text_no_gh}");
    assert!(
        text_no_gh.contains("Sign in to GitHub: gh auth login")
            && text_no_gh
                .contains("Install Codex and Claude Code: pdd setup --yes --agent codex,claude"),
        "{text_no_gh}"
    );
}

#[cfg(unix)]
#[test]
fn p0_3_uninstall_surgically_prunes_pdd_entries_and_preserves_unknown_cache_node_modules_and_runtime_files(
) {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state_dir = tmp.path().join("custom-pdd-state");
    let rc_dir = tmp.path().join("custom-runtime-client");
    fs::create_dir_all(&home).unwrap();

    // Codex's exact scenario: PDD_STATE_DIR has real PDD artifacts (`accounts-state.json`,
    // `agy-runtime/session-1/...`, verified `cache/lint/<64-hex>.json`) AND an unrelated
    // user file `cache/user-notes.txt`.
    fs::create_dir_all(state_dir.join("cache/lint")).unwrap();
    fs::create_dir_all(state_dir.join("agy-runtime/session-1/home/.gemini")).unwrap();
    fs::write(state_dir.join("accounts-state.json"), r#"{"accounts":[]}"#).unwrap();
    fs::write(
        state_dir.join("agy-runtime/session-1/home/.gemini/settings.json"),
        "{}\n",
    )
    .unwrap();
    let hex_key = "a".repeat(64);
    let pdd_lint_cache = state_dir.join(format!("cache/lint/{hex_key}.json"));
    fs::write(
        &pdd_lint_cache,
        serde_json::json!({
            "cache_schema": "pdd.ai-lint-cache.v1",
            "cache_key": hex_key,
            "findings": []
        })
        .to_string(),
    )
    .unwrap();
    let user_cache_notes = state_dir.join("cache/user-notes.txt");
    fs::write(&user_cache_notes, "keep my personal notes!\n").unwrap();

    // Generic `node_modules/` in runtime-client containing BOTH `@promptdriven/runtime-client`
    // AND an unrelated user package `my-user-pkg`.
    let rc_pkg = rc_dir.join("node_modules/@promptdriven/runtime-client");
    let user_pkg = rc_dir.join("node_modules/my-user-pkg/index.js");
    fs::create_dir_all(&rc_pkg).unwrap();
    fs::create_dir_all(user_pkg.parent().unwrap()).unwrap();
    fs::write(
        rc_pkg.join("package.json"),
        r#"{"name":"@promptdriven/runtime-client","version":"2.4.0"}"#,
    )
    .unwrap();
    fs::write(&user_pkg, "export const keep = true;\n").unwrap();

    // Mixed ~/.pdd/runtime with verified PDD artifacts AND unknown sibling files inside repos/ & batches/.
    let rt_dir = home.join(".pdd/runtime");
    fs::create_dir_all(rt_dir.join("repos")).unwrap();
    fs::create_dir_all(rt_dir.join("batches/b1")).unwrap();
    fs::create_dir_all(rt_dir.join("client-jit")).unwrap();
    fs::write(
        rt_dir.join("repos/repo1.json"),
        r#"{"last_batch_id":"b1","repoRoot":"/tmp/r"}"#,
    )
    .unwrap();
    let rt_repo_user = rt_dir.join("repos/user-repo-notes.txt");
    fs::write(&rt_repo_user, "keep repo notes\n").unwrap();
    fs::write(
        rt_dir.join("batches/b1/summary.json"),
        r#"{"batch_id":"b1","rows":[]}"#,
    )
    .unwrap();
    let rt_batch_user = rt_dir.join("batches/b1/user-memo.txt");
    fs::write(&rt_batch_user, "keep batch memo\n").unwrap();
    fs::write(rt_dir.join("client-jit/inventory.sqlite"), "").unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state_dir.to_string_lossy().into_owned(),
    );
    env.insert(
        "PDD_RUNTIME_CLIENT_HOME".to_string(),
        rc_dir.to_string_lossy().into_owned(),
    );

    // 1. Dry-run previews surgical entries, clarifies agy-runtime vs native ~/.claude/~/.codex,
    //    and changes NOTHING on disk.
    let mut dry_out = Vec::new();
    let mut dry_err = Vec::new();
    let dry_code = run_uninstall(
        &UninstallOptions {
            env: &env,
            yes: false,
            dry_run: true,
            interactive: false,
            verbose: false,
        },
        None,
        Cursor::new(Vec::<u8>::new()),
        &mut dry_out,
        &mut dry_err,
    );
    assert_eq!(dry_code, 0);
    let dry_text = String::from_utf8_lossy(&dry_out);
    assert!(dry_text.contains("accounts-state.json"), "{dry_text}");
    assert!(dry_text.contains("agy-runtime/session-*"), "{dry_text}");
    assert!(
        dry_text.contains("native ~/.claude and ~/.codex"),
        "{dry_text}"
    );
    assert!(!dry_text.contains("user-notes.txt"), "{dry_text}");
    assert!(!dry_text.contains("my-user-pkg"), "{dry_text}");
    assert!(state_dir.join("accounts-state.json").is_file());
    assert!(user_cache_notes.is_file());

    // 2. Real uninstall with --yes removes ONLY verified PDD artifacts and preserves EVERY unknown file!
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_uninstall(
        &UninstallOptions {
            env: &env,
            yes: true,
            dry_run: false,
            interactive: false,
            verbose: false,
        },
        None,
        Cursor::new(Vec::<u8>::new()),
        &mut out,
        &mut err,
    );
    assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&err));

    // Verified PDD artifacts deleted:
    assert!(!state_dir.join("accounts-state.json").exists());
    assert!(!state_dir.join("agy-runtime").exists());
    assert!(!pdd_lint_cache.exists());
    assert!(
        !state_dir.join("cache/lint").exists(),
        "empty cache/lint dir should be pruned"
    );
    assert!(!rc_pkg.exists());
    assert!(
        !rc_dir.join("node_modules/@promptdriven").exists(),
        "empty @promptdriven scope dir should be pruned"
    );
    assert!(!rt_dir.join("repos/repo1.json").exists());
    assert!(!rt_dir.join("batches/b1/summary.json").exists());
    assert!(!rt_dir.join("client-jit").exists());

    // Unrelated user files and their non-empty parent dirs MUST remain 100% intact!
    assert_eq!(
        fs::read_to_string(&user_cache_notes).unwrap(),
        "keep my personal notes!\n"
    );
    assert_eq!(
        fs::read_to_string(&user_pkg).unwrap(),
        "export const keep = true;\n"
    );
    assert_eq!(
        fs::read_to_string(&rt_repo_user).unwrap(),
        "keep repo notes\n"
    );
    assert_eq!(
        fs::read_to_string(&rt_batch_user).unwrap(),
        "keep batch memo\n"
    );

    // 3. Subsequent non-interactive uninstall WITHOUT --yes sees nothing left to remove and exits 0!
    let mut clean_out = Vec::new();
    let mut clean_err = Vec::new();
    let clean_code = run_uninstall(
        &UninstallOptions {
            env: &env,
            yes: false,
            dry_run: false,
            interactive: false,
            verbose: false,
        },
        None,
        Cursor::new(Vec::<u8>::new()),
        &mut clean_out,
        &mut clean_err,
    );
    assert_eq!(
        clean_code,
        0,
        "stderr={}",
        String::from_utf8_lossy(&clean_err)
    );
    assert!(
        String::from_utf8_lossy(&clean_out).contains("Nothing left to remove"),
        "{}",
        String::from_utf8_lossy(&clean_out)
    );
    assert!(user_cache_notes.is_file());
    assert!(user_pkg.is_file());
}

#[cfg(unix)]
#[test]
fn p0_3_uninstall_re_verifies_state_dir_against_toctou_foreign_files_before_deleting() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state_dir = tmp.path().join("toctou-state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state_dir).unwrap();
    fs::write(state_dir.join("accounts-state.json"), r#"{"accounts":[]}"#).unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state_dir.to_string_lossy().into_owned(),
    );

    // Initially pure PDD state dir -> planned as whole state_dir.
    assert_eq!(
        plan_uninstall(&env).state_dir.as_deref(),
        Some(state_dir.as_path())
    );

    // Simulate TOCTOU: foreign files appear in `state_dir` AFTER planning and right BEFORE
    // state_dir pruning (inside the restore callback which executes right before state cleanup).
    let injected_cache_file = state_dir.join("cache/toctou-user-notes.txt");
    let injected_root_file = state_dir.join("toctou-precious.txt");
    let mut inject_toctou = || -> Result<(), String> {
        fs::create_dir_all(injected_cache_file.parent().unwrap()).unwrap();
        fs::write(&injected_cache_file, "appeared mid-uninstall\n").unwrap();
        fs::write(&injected_root_file, "do not delete me\n").unwrap();
        Ok(())
    };

    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_uninstall(
        &UninstallOptions {
            env: &env,
            yes: true,
            dry_run: false,
            interactive: false,
            verbose: false,
        },
        Some(&mut inject_toctou),
        Cursor::new(Vec::<u8>::new()),
        &mut out,
        &mut err,
    );
    assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&err));
    assert!(!state_dir.join("accounts-state.json").exists());
    assert_eq!(
        fs::read_to_string(&injected_cache_file).unwrap(),
        "appeared mid-uninstall\n",
        "TOCTOU re-verification must preserve newly added cache/ files"
    );
    assert_eq!(
        fs::read_to_string(&injected_root_file).unwrap(),
        "do not delete me\n",
        "TOCTOU re-verification must preserve newly added root files"
    );
}

#[cfg(unix)]
#[test]
fn p0_3_clean_machine_exits_0_without_yes_and_claude_restore_previews_and_gates_cleanly() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    fs::create_dir_all(&home).unwrap();
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    assert!(plan_uninstall(&env).is_empty());

    // 1. Clean machine (empty plan + no Claude gateway restore), non-interactive WITHOUT --yes -> exit 0!
    let mut clean_out = Vec::new();
    let mut clean_err = Vec::new();
    let clean_code = run_uninstall(
        &UninstallOptions {
            env: &env,
            yes: false,
            dry_run: false,
            interactive: false,
            verbose: false,
        },
        None,
        Cursor::new(Vec::<u8>::new()),
        &mut clean_out,
        &mut clean_err,
    );
    assert_eq!(
        clean_code, 0,
        "clean machine must exit 0 even without --yes"
    );
    assert!(clean_err.is_empty());
    assert!(String::from_utf8_lossy(&clean_out).contains("Nothing left to remove"));

    // 2. Empty plan WITH Claude gateway restore:
    //    a) --dry-run previews Claude gateway config restore, does NOT invoke callback, exits 0.
    let mut calls = 0usize;
    {
        let mut restore = || -> Result<(), String> {
            calls += 1;
            Ok(())
        };
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run_uninstall(
            &UninstallOptions {
                env: &env,
                yes: false,
                dry_run: true,
                interactive: false,
                verbose: false,
            },
            Some(&mut restore),
            Cursor::new(Vec::<u8>::new()),
            &mut out,
            &mut err,
        );
        assert_eq!(code, 0);
        assert_eq!(calls, 0);
        let text = String::from_utf8_lossy(&out);
        assert!(text.contains("Claude gateway config restore"), "{text}");
        assert!(text.contains("Dry run: no files were changed"), "{text}");
    }

    //    b) Non-interactive WITHOUT --yes requires --yes (exit 2) and does NOT call restore.
    {
        let mut restore = || -> Result<(), String> {
            calls += 1;
            Ok(())
        };
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run_uninstall(
            &UninstallOptions {
                env: &env,
                yes: false,
                dry_run: false,
                interactive: false,
                verbose: false,
            },
            Some(&mut restore),
            Cursor::new(Vec::<u8>::new()),
            &mut out,
            &mut err,
        );
        assert_eq!(code, 2);
        assert_eq!(calls, 0);
        assert!(String::from_utf8_lossy(&err).contains("requires --yes"));
    }

    //    c) Interactive decline ("n\n") previews Claude restore, cancels, does NOT call restore.
    {
        let mut restore = || -> Result<(), String> {
            calls += 1;
            Ok(())
        };
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run_uninstall(
            &UninstallOptions {
                env: &env,
                yes: false,
                dry_run: false,
                interactive: true,
                verbose: false,
            },
            Some(&mut restore),
            Cursor::new(b"n\n".to_vec()),
            &mut out,
            &mut err,
        );
        assert_eq!(code, 0);
        assert_eq!(calls, 0);
        let text = String::from_utf8_lossy(&out);
        assert!(text.contains("Claude gateway config restore"), "{text}");
        assert!(text.contains("Canceled"), "{text}");
    }

    //    d) Interactive confirm ("y\n") invokes restore and reports restoration cleanly.
    {
        let mut restore = || -> Result<(), String> {
            calls += 1;
            Ok(())
        };
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run_uninstall(
            &UninstallOptions {
                env: &env,
                yes: false,
                dry_run: false,
                interactive: true,
                verbose: false,
            },
            Some(&mut restore),
            Cursor::new(b"y\n".to_vec()),
            &mut out,
            &mut err,
        );
        assert_eq!(code, 0);
        assert_eq!(calls, 1);
        assert!(String::from_utf8_lossy(&out).contains("Restored: Claude gateway config."));
    }

    // 3. Partial state_dir (with state_entries) preserves PDD state when Claude restore fails.
    let partial_state = tmp.path().join("partial-state");
    fs::create_dir_all(partial_state.join("cache")).unwrap();
    fs::write(partial_state.join("accounts-state.json"), "{}\n").unwrap();
    fs::write(partial_state.join("cache/user-notes.txt"), "keep\n").unwrap();
    env.insert(
        "PDD_STATE_DIR".to_string(),
        partial_state.to_string_lossy().into_owned(),
    );
    let mut failing = || -> Result<(), String> { Err("backup unreadable".to_string()) };
    let mut out_fail = Vec::new();
    let mut err_fail = Vec::new();
    let code_fail = run_uninstall(
        &UninstallOptions {
            env: &env,
            yes: true,
            dry_run: false,
            interactive: false,
            verbose: false,
        },
        Some(&mut failing),
        Cursor::new(Vec::<u8>::new()),
        &mut out_fail,
        &mut err_fail,
    );
    assert_eq!(code_fail, 1);
    assert!(
        partial_state.join("accounts-state.json").is_file(),
        "partial state_dir PDD entries must be preserved when Claude restore fails"
    );
    assert!(partial_state.join("cache/user-notes.txt").is_file());
}

#[cfg(unix)]
#[test]
fn p1_1_uninstall_preserves_non_executable_modes_on_mcp_config_files() {
    use std::os::unix::fs::PermissionsExt;

    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let codex_file = home.join(".codex/config.toml");
    let claude_file = home.join(".claude.json");
    fs::create_dir_all(codex_file.parent().unwrap()).unwrap();

    fs::write(
        &codex_file,
        concat!(
            "model = \"o3\"\n\n",
            "[mcp_servers.other]\n",
            "command = \"other-mcp\"\n",
            "args = []\n\n",
            "[mcp_servers.pdd]\n",
            "command = \"/usr/local/bin/pdd\"\n",
            "args = [\"mcp\"]\n",
            "default_tools_approval_mode = \"approve\"\n",
            "tool_timeout_sec = 600\n\n",
            "[mcp_servers.pdd.env]\n",
            "PDD_CUSTOM = \"1\"\n",
        ),
    )
    .unwrap();
    fs::set_permissions(&codex_file, fs::Permissions::from_mode(0o600)).unwrap();

    fs::write(
        &claude_file,
        serde_json::to_string_pretty(&serde_json::json!({
            "theme": "dark",
            "mcpServers": {
                "other": { "command": "other-mcp", "args": [] },
                "pdd": { "type": "stdio", "command": "/usr/local/bin/pdd", "args": ["mcp"] }
            }
        }))
        .unwrap(),
    )
    .unwrap();
    fs::set_permissions(&claude_file, fs::Permissions::from_mode(0o644)).unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert("PATH".to_string(), String::new());

    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_uninstall(
        &UninstallOptions {
            env: &env,
            yes: true,
            dry_run: false,
            interactive: false,
            verbose: false,
        },
        None,
        Cursor::new(Vec::<u8>::new()),
        &mut out,
        &mut err,
    );
    assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&err));

    let codex_mode = fs::metadata(&codex_file).unwrap().permissions().mode() & 0o777;
    let claude_mode = fs::metadata(&claude_file).unwrap().permissions().mode() & 0o777;
    assert_eq!(
        codex_mode & 0o111,
        0,
        "codex config must remain non-executable, got {codex_mode:#o}"
    );
    assert_eq!(
        claude_mode & 0o111,
        0,
        "claude config must remain non-executable, got {claude_mode:#o}"
    );
    assert_eq!(codex_mode, 0o600, "codex config must preserve 0o600");
    assert_eq!(claude_mode, 0o644, "claude config must preserve 0o644");

    let codex_after = fs::read_to_string(&codex_file).unwrap();
    assert!(!codex_after.contains("[mcp_servers.pdd]"), "{codex_after}");
    assert!(
        !codex_after.contains("[mcp_servers.pdd.env]"),
        "{codex_after}"
    );
    assert!(codex_after.contains("[mcp_servers.other]"), "{codex_after}");

    let claude_after: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&claude_file).unwrap()).unwrap();
    assert!(claude_after["mcpServers"].get("pdd").is_none());
    assert_eq!(claude_after["mcpServers"]["other"]["command"], "other-mcp");
}

#[cfg(unix)]
#[test]
fn p0_3_uninstall_dry_run_summarizes_runner_caches_by_default_and_expands_with_verbose() {
    use pdd_infra::managed_assets::{COMPLETE_MARKER, EMBEDDED_RUNNERS};

    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let rc_dir = home.join(".pdd/runtime-client");
    fs::create_dir_all(&rc_dir).unwrap();
    // Add an unrelated file so scan_runtime_client_dir yields Partial with per-file runner entries.
    fs::write(rc_dir.join("keep-custom.txt"), "keep\n").unwrap();
    for idx in 0..8 {
        let digest = rc_dir.join("runners").join(format!("{idx:064x}"));
        fs::create_dir_all(&digest).unwrap();
        fs::write(digest.join(COMPLETE_MARKER), "ok\n").unwrap();
        for asset in EMBEDDED_RUNNERS {
            fs::write(digest.join(asset.name), "// runner asset\n").unwrap();
        }
    }
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_RUNTIME_CLIENT_HOME".to_string(),
        rc_dir.to_string_lossy().into_owned(),
    );

    let mut summary_out = Vec::new();
    let mut summary_err = Vec::new();
    let code = run_uninstall(
        &UninstallOptions {
            env: &env,
            yes: false,
            dry_run: true,
            interactive: false,
            verbose: false,
        },
        None,
        Cursor::new(Vec::<u8>::new()),
        &mut summary_out,
        &mut summary_err,
    );
    assert_eq!(code, 0);
    let summary_text = String::from_utf8_lossy(&summary_out);
    assert!(
        summary_text.contains("8 runner dirs"),
        "expected runner dir count summary:\n{summary_text}"
    );
    assert!(
        summary_text.contains("--verbose"),
        "expected --verbose hint:\n{summary_text}"
    );
    assert!(
        summary_text.lines().count() <= 20,
        "summary dry-run should stay concise (got {} lines):\n{summary_text}",
        summary_text.lines().count()
    );

    let mut verbose_out = Vec::new();
    let mut verbose_err = Vec::new();
    let vcode = run_uninstall(
        &UninstallOptions {
            env: &env,
            yes: false,
            dry_run: true,
            interactive: false,
            verbose: true,
        },
        None,
        Cursor::new(Vec::<u8>::new()),
        &mut verbose_out,
        &mut verbose_err,
    );
    assert_eq!(vcode, 0);
    let verbose_text = String::from_utf8_lossy(&verbose_out);
    assert!(
        verbose_text.contains("Runtime client cache entry:") && verbose_text.lines().count() > 80,
        "expected full per-file listing under --verbose (got {} lines)",
        verbose_text.lines().count()
    );
}

#[cfg(unix)]
#[test]
fn p0_3_path_diagnostic_deduplicates_usr_merged_symlinks_and_emits_single_version_line() {
    use pdd_setup::install::path_diag::path_diagnostic;
    use std::os::unix::fs::symlink;

    let tmp = tempdir().unwrap();
    let usr_bin = tmp.path().join("usr/bin");
    fs::create_dir_all(&usr_bin).unwrap();
    let real_bin = usr_bin.join("pdd");
    write_exec(&real_bin, "#!/bin/sh\necho 0.2.4\n");
    let merged_bin = tmp.path().join("bin");
    symlink(&usr_bin, &merged_bin).unwrap();

    // Usr-merged PATH (`/usr/bin` and `/bin` -> `/usr/bin`) pointing to the same canonical binary
    // must NOT report a duplicate install conflict.
    let mut env = BTreeMap::new();
    env.insert(
        "HOME".to_string(),
        tmp.path().to_string_lossy().into_owned(),
    );
    env.insert(
        "PATH".to_string(),
        format!("{}:{}", usr_bin.display(), merged_bin.display()),
    );
    let clean = path_diagnostic(None, Some(&real_bin), tmp.path(), &env, "version");
    assert!(
        clean.is_empty(),
        "usr-merged symlink must not warn: {clean:?}"
    );

    // A genuinely distinct second binary on PATH emits at most 1 hint line pointing to `pdd doctor`.
    let other_dir = tmp.path().join("other/bin");
    fs::create_dir_all(&other_dir).unwrap();
    let other_bin = other_dir.join("pdd");
    write_exec(&other_bin, "#!/bin/sh\necho 0.2.1\n");
    env.insert(
        "PATH".to_string(),
        format!(
            "{}:{}:{}",
            usr_bin.display(),
            merged_bin.display(),
            other_dir.display()
        ),
    );
    let hint = path_diagnostic(None, Some(&real_bin), tmp.path(), &env, "version");
    assert_eq!(hint.len(), 1, "expected single hint line: {hint:?}");
    assert!(hint[0].contains("pdd doctor"), "{hint:?}");
}
