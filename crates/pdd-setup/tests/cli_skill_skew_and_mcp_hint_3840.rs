use pdd_setup::doctor::{collect_doctor_report, format_doctor_report, DoctorOptions};
use pdd_setup::mcp::{setup_agent_mcp, SetupMcpOptions};
use pdd_setup::skills::{
    format_cli_skill_skew_warnings, setup_skills, sync_owned_user_skills, SetupSkillsOptions,
    SyncSkillsOptions, BUNDLED_VERSION, PDD_SKILL_NAMES,
};
use pdd_setup::{run_setup, RunSetupOptions};
use std::collections::BTreeMap;
use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};

fn base_env(home: &Path) -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "USERPROFILE".to_string(),
        home.to_string_lossy().into_owned(),
    );
    env.insert("PATH".to_string(), String::new());
    env
}

fn write_skill_md(dir: &Path, name: &str, version: &str, body: &str) {
    fs::create_dir_all(dir).unwrap();
    fs::write(
        dir.join("SKILL.md"),
        format!("---\nname: {name}\nmetadata:\n  pdd-skills: {version}\n---\n{body}\n"),
    )
    .unwrap();
}

fn write_skill_marker(dir: &Path, version: &str, digest: &str) {
    fs::write(
        dir.join(".pdd-skill.json"),
        format!("{{\"package\":\"pdd\",\"version\":\"{version}\",\"digest\":\"{digest}\"}}\n"),
    )
    .unwrap();
}

fn make_pkg(root: &Path, version: &str) -> PathBuf {
    let pkg = root.join(format!("pkg-{version}"));
    fs::create_dir_all(&pkg).unwrap();
    fs::write(
        pkg.join("package.json"),
        format!("{{\"name\":\"@promptdriven/pdd\",\"version\":\"{version}\"}}\n"),
    )
    .unwrap();
    for name in PDD_SKILL_NAMES {
        write_skill_md(
            &pkg.join("skills").join(name),
            name,
            version,
            &format!("bundled {name} {version}"),
        );
    }
    pkg
}

#[test]
fn cli_older_than_installed_skill_warns_with_pdd_update_and_refuses_downgrade() {
    let tmp = tempfile::tempdir().unwrap();
    let home = tmp.path().join("home");
    let cwd = tmp.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    // Seed a newer /pdd skill (9.9.9) in BOTH ~/.claude/skills/pdd and ~/.agents/skills/pdd
    // to verify deduplication across roots and preservation without downgrade.
    let claude_pdd = home.join(".claude/skills/pdd");
    let agents_pdd = home.join(".agents/skills/pdd");
    let newer_body = "Future PDD 9.9.9 skill instructions — must never be downgraded";
    write_skill_md(&claude_pdd, "pdd", "9.9.9", newer_body);
    write_skill_md(&agents_pdd, "pdd", "9.9.9", newer_body);

    let env = base_env(&home);

    // 1. setup_skills records newer_skills and refuses downgrade.
    let skill_results = setup_skills(&SetupSkillsOptions {
        package_root: None,
        cwd: &cwd,
        home: &home,
        claude_config_dir: None,
        codex_home: None,
        skills_dir: None,
        env: &env,
    })
    .unwrap();
    let newer_entries: Vec<_> = skill_results
        .iter()
        .flat_map(|r| r.newer_skills.iter().cloned())
        .collect();
    assert_eq!(
        newer_entries.len(),
        2,
        "expected both roots to record newer pdd skill: {newer_entries:?}"
    );
    assert!(newer_entries.iter().all(|e| e.name == "pdd"
        && e.installed_version == "9.9.9"
        && e.cli_version == BUNDLED_VERSION));

    // Deduplicated warning collapses identical (cli_version, installed_version) across roots into 1 line.
    let home_str = home.to_string_lossy().into_owned();
    let deduped = format_cli_skill_skew_warnings(&newer_entries, Some(&home_str));
    assert_eq!(
        deduped.len(),
        1,
        "expected a single deduplicated warning across both roots: {deduped:?}"
    );
    assert!(
        deduped[0].contains(BUNDLED_VERSION)
            && deduped[0].contains("9.9.9")
            && deduped[0].contains("pdd update"),
        "warning must name CLI version, skill version, and pdd update: {}",
        deduped[0]
    );

    // Newer SKILL.md files must remain completely untouched (no downgrade).
    assert!(fs::read_to_string(claude_pdd.join("SKILL.md"))
        .unwrap()
        .contains(newer_body));
    assert!(fs::read_to_string(agents_pdd.join("SKILL.md"))
        .unwrap()
        .contains(newer_body));

    // 2. Full run_setup prints the deduplicated warning naming both versions and `pdd update`.
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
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
        &mut stdout,
        &mut stderr,
    );
    assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&stderr));
    let out = String::from_utf8_lossy(&stdout);
    let warning_lines: Vec<&str> = out
        .lines()
        .filter(|line| line.starts_with("Warning: pdd CLI "))
        .collect();
    assert_eq!(
        warning_lines.len(),
        1,
        "run_setup should emit one deduplicated version-skew warning:\n{out}"
    );
    assert!(
        warning_lines[0].contains(BUNDLED_VERSION)
            && warning_lines[0].contains("9.9.9")
            && warning_lines[0].contains("pdd update"),
        "skew warning missing versions or pdd update:\n{}",
        warning_lines[0]
    );
    assert!(
        out.contains("Step 6/6 — Next")
            && out.contains("Update pdd CLI: pdd update")
            && out.contains("Setup incomplete: "),
        "finish summary should flag CLI update step:\n{out}"
    );
    // Newer skill still untouched after full run_setup.
    assert!(fs::read_to_string(claude_pdd.join("SKILL.md"))
        .unwrap()
        .contains("pdd-skills: 9.9.9"));
    assert!(fs::read_to_string(claude_pdd.join("SKILL.md"))
        .unwrap()
        .contains(newer_body));
}

#[test]
fn sync_owned_user_skills_warns_on_cli_older_including_prerelease_and_cached_sync_state() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let home = root.join("home");
    let state = root.join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::write(home.join(".claude.json"), "{}\n").unwrap();

    let pkg_release = make_pkg(root, "0.2.0");
    let pkg_rc = make_pkg(root, "0.2.0-rc.1");
    let env = base_env(&home);

    // Install 0.2.0 release skills first.
    setup_skills(&SetupSkillsOptions {
        package_root: Some(&pkg_release),
        cwd: root,
        home: &home,
        claude_config_dir: None,
        codex_home: None,
        skills_dir: None,
        env: &env,
    })
    .unwrap();

    // Seed skills-sync.json at 0.2.0 (simulating prior run by newer CLI).
    fs::write(
        state.join("skills-sync.json"),
        "{\"version\":\"0.2.0\",\"skills\":[\"pdd\",\"autopilot\"]}\n",
    )
    .unwrap();

    // Running prerelease CLI 0.2.0-rc.1 (< 0.2.0) must warn with pdd update and refuse downgrade,
    // both with force=false (cached skills-sync.json path) and force=true.
    for force in [false, true] {
        let outcome = sync_owned_user_skills(&SyncSkillsOptions {
            package_root: Some(&pkg_rc),
            home: &home,
            claude_config_dir: None,
            codex_home: None,
            state_root: Some(&state),
            env: &env,
            force,
        });
        assert!(outcome.errors.is_empty());
        assert!(
            outcome.updated.is_empty(),
            "must not downgrade (force={force})"
        );
        assert!(
            !outcome.newer_skills.is_empty(),
            "must detect newer skills (force={force})"
        );
        assert_eq!(
            outcome.warnings.len(),
            1,
            "expected deduplicated skew warning (force={force}): {:?}",
            outcome.warnings
        );
        assert!(
            outcome.warnings[0].contains("0.2.0-rc.1")
                && outcome.warnings[0].contains("0.2.0")
                && outcome.warnings[0].contains("pdd update"),
            "unexpected warning (force={force}): {}",
            outcome.warnings[0]
        );
        // Installed skill and sync stamp remain at 0.2.0.
        assert!(fs::read_to_string(home.join(".claude/skills/pdd/SKILL.md"))
            .unwrap()
            .contains("bundled pdd 0.2.0"));
        assert!(fs::read_to_string(state.join("skills-sync.json"))
            .unwrap()
            .contains("\"0.2.0\""));
    }
}

#[test]
fn equal_and_older_skill_versions_do_not_emit_cli_older_skew_warning() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let home = root.join("home");
    let state = root.join("state");
    let cwd = root.join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let env = base_env(&home);

    // Case 1: Older skill (0.1.50) gets upgraded cleanly with NO CLI-older skew warning.
    let claude_pdd = home.join(".claude/skills/pdd");
    write_skill_md(&claude_pdd, "pdd", "0.1.50", "old skill");
    write_skill_marker(&claude_pdd, "0.1.50", "old-digest");

    let mut out_old = Vec::new();
    let mut err_old = Vec::new();
    let code_old = run_setup(
        &RunSetupOptions {
            package_root: None,
            current_bin: Some(root.join("pdd").as_path()),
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
        &mut out_old,
        &mut err_old,
    );
    assert_eq!(code_old, 0, "stderr={}", String::from_utf8_lossy(&err_old));
    let out_old_str = String::from_utf8_lossy(&out_old);
    assert!(
        !out_old_str.contains("is older than installed PDD")
            && !out_old_str.contains("Update pdd CLI: pdd update"),
        "older skill must not emit CLI-older skew warning:\n{out_old_str}"
    );
    assert!(
        fs::read_to_string(claude_pdd.join(".pdd-skill.json"))
            .unwrap()
            .contains(BUNDLED_VERSION),
        "older skill should have been upgraded to {BUNDLED_VERSION}"
    );

    // Case 2: Equal version (now at BUNDLED_VERSION) emits NO skew warning in setup, sync, or doctor.
    let mut out_eq = Vec::new();
    let mut err_eq = Vec::new();
    let code_eq = run_setup(
        &RunSetupOptions {
            package_root: None,
            current_bin: Some(root.join("pdd").as_path()),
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
        &mut out_eq,
        &mut err_eq,
    );
    assert_eq!(code_eq, 0);
    let out_eq_str = String::from_utf8_lossy(&out_eq);
    assert!(
        !out_eq_str.contains("is older than installed PDD")
            && !out_eq_str.contains("Update pdd CLI: pdd update"),
        "equal version must not emit CLI-older skew warning:\n{out_eq_str}"
    );

    let sync_eq = sync_owned_user_skills(&SyncSkillsOptions {
        package_root: None,
        home: &home,
        claude_config_dir: None,
        codex_home: None,
        state_root: Some(&state),
        env: &env,
        force: true,
    });
    assert!(sync_eq.newer_skills.is_empty());
    assert!(sync_eq.warnings.is_empty());

    let report_eq = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: Some(root.join("pdd").as_path()),
        cwd: &cwd,
        env: &env,
        home: Some(&home),
        json: false,
        check_login_shells: false,
        probe_timeout_ms: Some(500),
        node_version: Some("22.16.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: None,
        spawn_override: None,
        hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
        cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
    });
    assert!(
        !report_eq
            .findings
            .iter()
            .any(|f| f.code == "skills-newer-than-cli"),
        "equal version must not emit skills-newer-than-cli: {:?}",
        report_eq.findings
    );
}

#[test]
fn doctor_surfaces_cli_older_than_installed_skill_read_only_with_pdd_update() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let home = root.join("home");
    let cwd = root.join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    // Seed newer unmarked frontmatter skill in ~/.claude/skills/pdd (9.9.9)
    // and newer marked skill in ~/.agents/skills/pdd (9.9.9).
    let claude_pdd = home.join(".claude/skills/pdd");
    let claude_auto = home.join(".claude/skills/autopilot");
    let orig_content = "---\nname: pdd\nmetadata:\n  pdd-skills: 9.9.9\n---\nnewer frontmatter\n";
    fs::create_dir_all(&claude_pdd).unwrap();
    fs::write(claude_pdd.join("SKILL.md"), orig_content).unwrap();
    write_skill_md(&claude_auto, "autopilot", "9.9.9", "newer autopilot");

    let env = base_env(&home);
    let report = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: Some(root.join("pdd").as_path()),
        cwd: &cwd,
        env: &env,
        home: Some(&home),
        json: false,
        check_login_shells: false,
        probe_timeout_ms: Some(500),
        node_version: Some("22.16.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: None,
        spawn_override: None,
        hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
        cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
    });

    assert_eq!(report.checks.skills.status, "warn");
    assert_eq!(report.exit_code, 1);
    let skew_finding = report
        .findings
        .iter()
        .find(|f| f.code == "skills-newer-than-cli")
        .unwrap_or_else(|| {
            panic!(
                "expected skills-newer-than-cli finding, got: {:?}",
                report.findings
            )
        });
    assert_eq!(skew_finding.severity, "warn");
    assert_eq!(skew_finding.remediation.as_deref(), Some("pdd update"));
    assert!(
        skew_finding.message.contains(BUNDLED_VERSION) && skew_finding.message.contains("9.9.9"),
        "doctor finding should name both versions: {}",
        skew_finding.message
    );
    assert!(
        report.remediations.iter().any(|r| r == "pdd update"),
        "remediations should include pdd update: {:?}",
        report.remediations
    );

    let home_str = home.to_string_lossy().into_owned();
    let formatted = format_doctor_report(&report, Some(&home_str));
    assert!(
        formatted.contains(BUNDLED_VERSION)
            && formatted.contains("9.9.9")
            && formatted.contains("fix: pdd update"),
        "formatted doctor report should surface version skew and pdd update:\n{formatted}"
    );

    // Strictly read-only: SKILL.md untouched and no marker written.
    assert_eq!(
        fs::read_to_string(claude_pdd.join("SKILL.md")).unwrap(),
        orig_content
    );
    assert!(!claude_pdd.join(".pdd-skill.json").exists());
}

#[test]
fn non_interactive_setup_keeps_mcp_configs_read_only_and_prints_yes_hint() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let home = root.join("home");
    let cwd = root.join("repo");
    fs::create_dir_all(home.join(".codex")).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let codex_cfg = home.join(".codex/config.toml");
    let claude_cfg = home.join(".claude.json");
    let orig_codex = "model = \"o3\"\n";
    let orig_claude = "{\n  \"theme\": \"dark\"\n}\n";
    fs::write(&codex_cfg, orig_codex).unwrap();
    fs::write(&claude_cfg, orig_claude).unwrap();

    let env = base_env(&home);

    // 1. Direct setup_agent_mcp in non-interactive mode without --yes.
    let mut mcp_out = Vec::new();
    let mut mcp_err = Vec::new();
    let mcp_code = setup_agent_mcp(
        &SetupMcpOptions {
            env: &env,
            pdd_command: "/usr/local/bin/pdd".to_string(),
            pdd_args: vec!["mcp".to_string()],
            interactive: false,
            yes: false,
            update_only: false,
        },
        Cursor::new(b"y\n".to_vec()),
        &mut mcp_out,
        &mut mcp_err,
    );
    assert_eq!(mcp_code, 0, "stderr={}", String::from_utf8_lossy(&mcp_err));
    let mcp_out_str = String::from_utf8_lossy(&mcp_out);
    assert!(
        mcp_out_str.contains("PDD MCP registration skipped in non-interactive mode")
            && mcp_out_str.contains("pdd setup --yes"),
        "expected explicit non-interactive `pdd setup --yes` hint:\n{mcp_out_str}"
    );
    assert!(
        !mcp_out_str.contains("[y/N"),
        "must not prompt interactively:\n{mcp_out_str}"
    );
    assert_eq!(fs::read_to_string(&codex_cfg).unwrap(), orig_codex);
    assert_eq!(fs::read_to_string(&claude_cfg).unwrap(), orig_claude);

    // 2. Full run_setup in non-interactive mode without --yes keeps configs read-only and prints hint.
    let mut setup_out = Vec::new();
    let mut setup_err = Vec::new();
    let setup_code = run_setup(
        &RunSetupOptions {
            package_root: None,
            current_bin: Some(root.join("pdd").as_path()),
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
        Cursor::new(Vec::<u8>::new()),
        &mut setup_out,
        &mut setup_err,
    );
    assert_eq!(
        setup_code,
        0,
        "stderr={}",
        String::from_utf8_lossy(&setup_err)
    );
    let setup_out_str = String::from_utf8_lossy(&setup_out);
    assert!(
        setup_out_str.contains("PDD MCP registration skipped in non-interactive mode")
            && setup_out_str.contains("pdd setup --yes"),
        "full non-interactive run_setup must print `pdd setup --yes` hint:\n{setup_out_str}"
    );
    assert!(
        setup_out_str.contains("Step 6/6 — Next")
            && setup_out_str.contains("Register PDD MCP tools: pdd setup --yes")
            && setup_out_str.contains("Setup incomplete: "),
        "finish summary should still mark MCP registration under Next:\n{setup_out_str}"
    );
    assert_eq!(fs::read_to_string(&codex_cfg).unwrap(), orig_codex);
    assert_eq!(fs::read_to_string(&claude_cfg).unwrap(), orig_claude);

    // 3. Interactive decline still says normal skipped message (not non-interactive mode).
    let mut decl_out = Vec::new();
    let mut decl_err = Vec::new();
    let decl_code = setup_agent_mcp(
        &SetupMcpOptions {
            env: &env,
            pdd_command: "/usr/local/bin/pdd".to_string(),
            pdd_args: vec!["mcp".to_string()],
            interactive: true,
            yes: false,
            update_only: false,
        },
        Cursor::new(b"n\n".to_vec()),
        &mut decl_out,
        &mut decl_err,
    );
    assert_eq!(decl_code, 0);
    let decl_str = String::from_utf8_lossy(&decl_out);
    assert!(decl_str.contains("PDD MCP registration skipped. No config change."));
    assert!(!decl_str.contains("non-interactive mode"));
    assert_eq!(fs::read_to_string(&codex_cfg).unwrap(), orig_codex);
    assert_eq!(fs::read_to_string(&claude_cfg).unwrap(), orig_claude);
}

#[test]
fn non_interactive_setup_with_yes_registers_mcp_cleanly() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let home = root.join("home");
    let cwd = root.join("repo");
    fs::create_dir_all(home.join(".codex")).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let codex_cfg = home.join(".codex/config.toml");
    let claude_cfg = home.join(".claude.json");
    fs::write(&codex_cfg, "model = \"o3\"\n").unwrap();
    fs::write(&claude_cfg, "{\n  \"theme\": \"dark\"\n}\n").unwrap();

    let env = base_env(&home);
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_setup(
        &RunSetupOptions {
            package_root: None,
            current_bin: Some(root.join("pdd").as_path()),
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
    assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&err));
    let out_str = String::from_utf8_lossy(&out);
    assert!(
        !out_str.contains("PDD MCP registration skipped"),
        "should not skip MCP when --yes is passed:\n{out_str}"
    );
    assert!(out_str.contains("Registered PDD MCP tools for Codex"));
    assert!(out_str.contains("Registered PDD MCP tools for Claude Code"));

    let codex_after = fs::read_to_string(&codex_cfg).unwrap();
    assert!(codex_after.contains("model = \"o3\""));
    assert!(codex_after.contains("[mcp_servers.pdd]"));
    assert!(codex_after.contains("\"mcp\""));

    let claude_after = fs::read_to_string(&claude_cfg).unwrap();
    assert!(claude_after.contains("\"theme\": \"dark\""));
    assert!(claude_after.contains("\"mcpServers\""));
    assert!(claude_after.contains("\"pdd\""));
}

#[test]
fn equal_version_sync_stamp_still_warns_when_newer_skill_installed_later() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let home = root.join("home");
    let state = root.join("state");
    let cwd = root.join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let env = base_env(&home);

    // 1. Initial setup + non-forced sync writes the equal-version skills-sync.json stamp.
    setup_skills(&SetupSkillsOptions {
        package_root: None,
        cwd: &cwd,
        home: &home,
        claude_config_dir: None,
        codex_home: None,
        skills_dir: None,
        env: &env,
    })
    .unwrap();

    let first_sync = sync_owned_user_skills(&SyncSkillsOptions {
        package_root: None,
        home: &home,
        claude_config_dir: None,
        codex_home: None,
        state_root: Some(&state),
        env: &env,
        force: false,
    });
    assert!(first_sync.errors.is_empty());
    assert!(first_sync.newer_skills.is_empty());
    assert!(first_sync.warnings.is_empty());
    assert!(
        fs::read_to_string(state.join("skills-sync.json"))
            .unwrap()
            .contains(BUNDLED_VERSION),
        "sync stamp should match current CLI version {BUNDLED_VERSION}"
    );

    // 2. Later, a newer 9.9.9 skill is installed (e.g. via `npx skills add`) while the equal-version stamp stays on disk.
    let claude_pdd = home.join(".claude/skills/pdd");
    let newer_body = "Upgraded later to 9.9.9 via external installer";
    write_skill_md(&claude_pdd, "pdd", "9.9.9", newer_body);

    // 3. Non-forced sync MUST still scan read-only and emit the version-skew warning without downgrading.
    let second_sync = sync_owned_user_skills(&SyncSkillsOptions {
        package_root: None,
        home: &home,
        claude_config_dir: None,
        codex_home: None,
        state_root: Some(&state),
        env: &env,
        force: false,
    });
    assert!(second_sync.errors.is_empty());
    assert!(
        second_sync.updated.is_empty(),
        "non-forced sync must not downgrade newer skill"
    );
    assert_eq!(second_sync.newer_skills.len(), 1);
    assert_eq!(second_sync.newer_skills[0].installed_version, "9.9.9");
    assert_eq!(second_sync.warnings.len(), 1);
    assert!(
        second_sync.warnings[0].contains(BUNDLED_VERSION)
            && second_sync.warnings[0].contains("9.9.9")
            && second_sync.warnings[0].contains("pdd update"),
        "expected pdd update skew warning after equal-version stamp: {:?}",
        second_sync.warnings
    );
    assert!(fs::read_to_string(claude_pdd.join("SKILL.md"))
        .unwrap()
        .contains(newer_body));
}

#[test]
fn older_marker_never_masks_newer_skill_md_frontmatter_in_setup_sync_or_doctor() {
    for marker_ver in [BUNDLED_VERSION, "0.1.50"] {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let home = root.join("home");
        let state = root.join("state");
        let cwd = root.join("repo");
        fs::create_dir_all(&home).unwrap();
        fs::create_dir_all(&state).unwrap();
        fs::create_dir_all(&cwd).unwrap();

        let env = base_env(&home);

        // Install bundled skills first, then leave a marker at `marker_ver` (<= CLI)
        // while overwriting SKILL.md with newer frontmatter `pdd-skills: 9.9.9`.
        setup_skills(&SetupSkillsOptions {
            package_root: None,
            cwd: &cwd,
            home: &home,
            claude_config_dir: None,
            codex_home: None,
            skills_dir: None,
            env: &env,
        })
        .unwrap();
        let claude_pdd = home.join(".claude/skills/pdd");
        let newer_body = "Newer SKILL.md 9.9.9 alongside older .pdd-skill.json marker";
        write_skill_md(&claude_pdd, "pdd", "9.9.9", newer_body);
        write_skill_marker(&claude_pdd, marker_ver, "older-marker-digest");

        // 1. run_setup detects skew, warns with pdd update, and refuses downgrade.
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run_setup(
            &RunSetupOptions {
                package_root: None,
                current_bin: Some(root.join("pdd").as_path()),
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
        assert_eq!(
            code,
            0,
            "marker_ver={marker_ver} stderr={}",
            String::from_utf8_lossy(&err)
        );
        let out_str = String::from_utf8_lossy(&out);
        assert!(
            out_str.contains(BUNDLED_VERSION)
                && out_str.contains("9.9.9")
                && out_str.contains("pdd update"),
            "run_setup missed skew when marker={marker_ver}:\n{out_str}"
        );
        assert!(
            fs::read_to_string(claude_pdd.join("SKILL.md"))
                .unwrap()
                .contains(newer_body),
            "run_setup must never downgrade 9.9.9 SKILL.md when marker={marker_ver}"
        );

        // 2. sync_owned_user_skills(force=true) detects skew and refuses downgrade.
        let sync_out = sync_owned_user_skills(&SyncSkillsOptions {
            package_root: None,
            home: &home,
            claude_config_dir: None,
            codex_home: None,
            state_root: Some(&state),
            env: &env,
            force: true,
        });
        assert!(sync_out.errors.is_empty());
        assert!(
            !sync_out.warnings.is_empty()
                && sync_out.warnings[0].contains(BUNDLED_VERSION)
                && sync_out.warnings[0].contains("9.9.9")
                && sync_out.warnings[0].contains("pdd update"),
            "sync missed skew when marker={marker_ver}: {:?}",
            sync_out.warnings
        );
        assert!(
            fs::read_to_string(claude_pdd.join("SKILL.md"))
                .unwrap()
                .contains(newer_body),
            "sync must never downgrade 9.9.9 SKILL.md when marker={marker_ver}"
        );

        // 3. doctor detects skills-newer-than-cli with fix `pdd update` read-only.
        let report = collect_doctor_report(&DoctorOptions {
            package_root: None,
            current_bin: Some(root.join("pdd").as_path()),
            cwd: &cwd,
            env: &env,
            home: Some(&home),
            json: false,
            check_login_shells: false,
            probe_timeout_ms: Some(500),
            node_version: Some("22.16.0"),
            system_roots: Some(&[]),
            login_shells: Some(&[]),
            uid_override: None,
            spawn_override: None,
            hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
            cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
        });
        let skew_finding = report
            .findings
            .iter()
            .find(|f| f.code == "skills-newer-than-cli")
            .unwrap_or_else(|| {
                panic!(
                    "doctor missed skills-newer-than-cli when marker={marker_ver}: {:?}",
                    report.findings
                )
            });
        assert_eq!(skew_finding.remediation.as_deref(), Some("pdd update"));
        assert!(
            skew_finding.message.contains(BUNDLED_VERSION)
                && skew_finding.message.contains("9.9.9"),
            "doctor finding missing versions for marker={marker_ver}: {}",
            skew_finding.message
        );
        let home_str = home.to_string_lossy().into_owned();
        let formatted = format_doctor_report(&report, Some(&home_str));
        assert!(
            formatted.contains("fix: pdd update") && formatted.contains("9.9.9"),
            "formatted doctor output missing pdd update for marker={marker_ver}:\n{formatted}"
        );
    }
}

#[test]
fn malformed_pdd_skills_frontmatter_with_trailing_garbage_is_rejected() {
    for raw_scalar in [
        "9.9.9garbage",
        "\"9.9.9garbage\"",
        "\"9.9.9\"garbage",
        "9.9.9 extra",
        "\"9.9.9'",
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let home = root.join("home");
        let state = root.join("state");
        let cwd = root.join("repo");
        fs::create_dir_all(&home).unwrap();
        fs::create_dir_all(&state).unwrap();
        fs::create_dir_all(&cwd).unwrap();

        let env = base_env(&home);

        // Seed a skill with a valid older marker AND malformed trailing-garbage `pdd-skills:` frontmatter.
        let claude_pdd = home.join(".claude/skills/pdd");
        fs::create_dir_all(&claude_pdd).unwrap();
        fs::write(
            claude_pdd.join("SKILL.md"),
            format!(
                "---\nname: pdd\nmetadata:\n  pdd-skills: {raw_scalar}\n---\nmalformed version\n"
            ),
        )
        .unwrap();
        write_skill_marker(&claude_pdd, "0.1.50", "old-digest");

        // 1. doctor must NOT classify trailing garbage as `skills-newer-than-cli`.
        let doc = collect_doctor_report(&DoctorOptions {
            package_root: None,
            current_bin: Some(root.join("pdd").as_path()),
            cwd: &cwd,
            env: &env,
            home: Some(&home),
            json: false,
            check_login_shells: false,
            probe_timeout_ms: Some(500),
            node_version: Some("22.16.0"),
            system_roots: Some(&[]),
            login_shells: Some(&[]),
            uid_override: None,
            spawn_override: None,
            hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
            cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
        });
        assert!(
            !doc.findings
                .iter()
                .any(|f| f.code == "skills-newer-than-cli"),
            "doctor must reject malformed frontmatter {raw_scalar}: {:?}",
            doc.findings
        );

        // 2. run_setup must NOT emit a CLI-older skew warning and MUST refresh the older marked copy.
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run_setup(
            &RunSetupOptions {
                package_root: None,
                current_bin: Some(root.join("pdd").as_path()),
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
        assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&err));
        let out_str = String::from_utf8_lossy(&out);
        assert!(
            !out_str.contains("is older than installed PDD")
                && !out_str.contains("Update pdd CLI: pdd update"),
            "setup must not emit skew warning for malformed {raw_scalar}:\n{out_str}"
        );
        assert!(
            fs::read_to_string(claude_pdd.join(".pdd-skill.json"))
                .unwrap()
                .contains(BUNDLED_VERSION),
            "older marked copy with malformed frontmatter {raw_scalar} should refresh to {BUNDLED_VERSION}"
        );

        // 3. Unmarked copy with trailing garbage must not emit a skew warning in sync either.
        let agents_pdd = home.join(".agents/skills/pdd");
        let _ = fs::remove_file(agents_pdd.join(".pdd-skill.json"));
        fs::write(
            agents_pdd.join("SKILL.md"),
            format!(
                "---\nname: pdd\nmetadata:\n  pdd-skills: {raw_scalar}\n---\nunmarked malformed\n"
            ),
        )
        .unwrap();
        let sync_res = sync_owned_user_skills(&SyncSkillsOptions {
            package_root: None,
            home: &home,
            claude_config_dir: None,
            codex_home: None,
            state_root: Some(&state),
            env: &env,
            force: true,
        });
        assert!(
            sync_res.newer_skills.is_empty() && sync_res.warnings.is_empty(),
            "sync must reject malformed {raw_scalar}: {:?}",
            sync_res.warnings
        );
    }
}

#[test]
fn doctor_deduplicates_newer_skill_findings_across_multiple_roots() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let home = root.join("home");
    let cwd = root.join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    // Seed identical newer `pdd` (9.9.9) and `autopilot` (9.9.9) in BOTH ~/.agents/skills and ~/.claude/skills.
    for root_rel in [".agents/skills", ".claude/skills"] {
        write_skill_md(
            &home.join(root_rel).join("pdd"),
            "pdd",
            "9.9.9",
            "newer pdd",
        );
        write_skill_md(
            &home.join(root_rel).join("autopilot"),
            "autopilot",
            "9.9.9",
            "newer autopilot",
        );
    }

    let env = base_env(&home);
    let report = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: Some(root.join("pdd").as_path()),
        cwd: &cwd,
        env: &env,
        home: Some(&home),
        json: false,
        check_login_shells: false,
        probe_timeout_ms: Some(500),
        node_version: Some("22.16.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: None,
        spawn_override: None,
        hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
        cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
    });

    let skew_findings: Vec<_> = report
        .findings
        .iter()
        .filter(|f| f.code == "skills-newer-than-cli")
        .collect();
    assert_eq!(
        skew_findings.len(),
        1,
        "expected a single deduplicated skills-newer-than-cli finding across both roots: {skew_findings:?}"
    );
    let msg_posix = skew_findings[0].message.replace('\\', "/");
    assert!(
        msg_posix.contains("~/.agents/skills")
            && msg_posix.contains("~/.claude/skills")
            && msg_posix.contains(BUNDLED_VERSION)
            && msg_posix.contains("9.9.9"),
        "deduplicated finding must list both roots and both versions: {}",
        skew_findings[0].message
    );
    assert_eq!(skew_findings[0].remediation.as_deref(), Some("pdd update"));

    let home_str = home.to_string_lossy().into_owned();
    let formatted = format_doctor_report(&report, Some(&home_str));
    assert_eq!(
        formatted
            .lines()
            .filter(|l| l.contains("is older than installed PDD"))
            .count(),
        1,
        "formatted doctor output should show one deduplicated skew bullet:\n{formatted}"
    );
    assert!(formatted.contains("fix: pdd update"), "{formatted}");
}
