use pdd_setup::doctor::{collect_doctor_report, format_doctor_report, DoctorOptions};
use pdd_setup::uninstall::{plan_uninstall, run_uninstall, UninstallOptions};
use pdd_setup::{run_setup, RunSetupOptions};
use std::collections::BTreeMap;
use std::fs;
use std::io::Cursor;
use tempfile::tempdir;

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

    // Managed runtime-client cache + PDD state dir containing a symlink into ~/.codex/auth.json!
    let rc_dir = home.join(".pdd/runtime-client/current");
    fs::create_dir_all(&rc_dir).unwrap();
    fs::write(rc_dir.join("marker.txt"), "cached\n").unwrap();

    let state_dir = home.join(".local/state/pdd");
    fs::create_dir_all(state_dir.join("codex-home")).unwrap();
    fs::write(state_dir.join("lease.json"), "{}\n").unwrap();
    symlink(&codex_auth, state_dir.join("codex-home/auth.json")).unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert("PATH".to_string(), String::new());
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
