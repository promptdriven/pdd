use pdd_setup::doctor::{collect_doctor_report, DoctorOptions};
use pdd_setup::skills::{
    find_skills, setup_skills, sync_owned_user_skills, user_skill_root_paths, user_skill_roots,
    SetupSkillsOptions, SyncSkillsOptions, BUNDLED_VERSION,
};
use pdd_setup::{run_setup, RunSetupOptions};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::io::Cursor;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use tempfile::tempdir;

fn write_file(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, content).unwrap();
}

fn write_stale_skill(root: &Path, name: &str, version: &str) {
    let dir = root.join(name);
    write_file(
        &dir.join("SKILL.md"),
        &format!(
            "---\nname: {name}\nmetadata:\n  pdd-skills: {version}\n---\nOld {name} {version}.\n"
        ),
    );
    write_file(
        &dir.join(".pdd-skill.json"),
        &format!(r#"{{"package":"pdd","version":"{version}","digest":"stale-{name}-{version}"}}"#),
    );
}

fn read_marker_version(skill_dir: &Path) -> String {
    let raw = fs::read_to_string(skill_dir.join(".pdd-skill.json")).unwrap();
    let val: Value = serde_json::from_str(&raw).unwrap();
    val["version"].as_str().unwrap().to_string()
}

fn base_env(home: &Path) -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert("PATH".to_string(), String::new());
    env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());
    env
}

fn doctor_in(
    cwd: &Path,
    home: &Path,
    env: &BTreeMap<String, String>,
) -> pdd_setup::doctor::DoctorReport {
    collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: None,
        cwd,
        env,
        home: Some(home),
        json: true,
        check_login_shells: false,
        probe_timeout_ms: Some(1_000),
        node_version: Some("v22.20.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(Some(1000)),
        spawn_override: None,
        hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
        cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
    })
}

fn seed_current_roots_with_stale_gemini_skills(
    home: &Path,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) {
    // Install current skills into ~/.agents/skills, ~/.claude/skills, and ~/.gemini/config/skills.
    setup_skills(&SetupSkillsOptions {
        package_root: None,
        cwd,
        home,
        claude_config_dir: None,
        codex_home: None,
        skills_dir: None,
        env,
    })
    .unwrap();
    let config_skills = home.join(".gemini/config/skills");
    let config_str = config_skills.to_string_lossy().into_owned();
    setup_skills(&SetupSkillsOptions {
        package_root: None,
        cwd,
        home,
        claude_config_dir: None,
        codex_home: None,
        skills_dir: Some(&config_str),
        env,
    })
    .unwrap();

    // Place stale 0.1.66 skills in ~/.gemini/skills (the directory loaded by agy).
    let gemini_skills = home.join(".gemini/skills");
    write_stale_skill(&gemini_skills, "pdd", "0.1.66");
    write_stale_skill(&gemini_skills, "autopilot", "0.1.66");
}

#[test]
fn doctor_flags_stale_gemini_skills_when_config_skills_is_current() {
    for with_antigravity_marker in [false, true] {
        let dir = tempdir().unwrap();
        let home = dir.path().join("home");
        let cwd = dir.path().join("repo");
        fs::create_dir_all(&home).unwrap();
        fs::create_dir_all(&cwd).unwrap();
        let env = base_env(&home);

        seed_current_roots_with_stale_gemini_skills(&home, &cwd, &env);
        if with_antigravity_marker {
            fs::create_dir_all(home.join(".gemini/antigravity-cli")).unwrap();
        }

        let report = doctor_in(&cwd, &home, &env);
        assert_eq!(
            report.checks.skills.status, "warn",
            "doctor must warn when ~/.gemini/skills is stale"
        );
        assert_eq!(report.exit_code, 1);

        let gemini_skills_str = home.join(".gemini/skills").to_string_lossy().into_owned();
        let gemini_root = report
            .checks
            .skills
            .roots
            .iter()
            .find(|r| r.root == gemini_skills_str)
            .expect("~/.gemini/skills must be audited by doctor");
        assert_eq!(gemini_root.status, "stale");
        assert_eq!(gemini_root.stale.as_deref(), Some("older"));
        assert!(!gemini_root.stale_skills.is_empty());
        assert!(gemini_root.stale_skills.iter().any(|s| s.name == "pdd"
            && s.state == "older"
            && s.version.as_deref() == Some("0.1.66")));
        assert_eq!(gemini_root.remediation.as_deref(), Some("pdd setup"));

        assert!(
            report.findings.iter().any(|f| f.code == "skills-stale"
                && f.path.as_deref() == Some(gemini_skills_str.as_str())),
            "findings must include a skills-stale entry for ~/.gemini/skills"
        );

        let config_skills_str = home
            .join(".gemini/config/skills")
            .to_string_lossy()
            .into_owned();
        let config_root = report
            .checks
            .skills
            .roots
            .iter()
            .find(|r| r.root == config_skills_str)
            .expect("~/.gemini/config/skills must also be audited");
        assert_eq!(config_root.status, "current");
    }
}

#[test]
fn auto_sync_and_setup_update_refresh_gemini_skills_and_preserve_custom_and_dev_symlinks() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    let state = dir.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();
    let env = base_env(&home);

    seed_current_roots_with_stale_gemini_skills(&home, &cwd, &env);

    let gemini_skills = home.join(".gemini/skills");
    // Add a retired PDD-managed skill, a non-PDD custom skill, and a dev checkout symlink.
    write_stale_skill(&gemini_skills, "pdd-bug", "0.1.39");
    write_file(
        &gemini_skills.join("my-custom-skill/SKILL.md"),
        "---\nname: my-custom-skill\n---\nUser custom skill.\n",
    );
    let dev_checkout = dir.path().join("dev-pdd");
    fs::create_dir_all(dev_checkout.join(".git")).unwrap();
    write_file(
        &dev_checkout.join("skills/pdd-setup/SKILL.md"),
        "---\nname: pdd-setup\nmetadata:\n  pdd-skills: 0.1.39\n---\nDev checkout.\n",
    );
    symlink(
        dev_checkout.join("skills/pdd-setup"),
        gemini_skills.join("pdd-setup"),
    )
    .unwrap();

    // Seed an older sync state marker so automatic once-per-version sync triggers with force=false.
    write_file(
        &state.join("skills-sync.json"),
        "{\"version\":\"0.1.66\"}\n",
    );

    let outcome = sync_owned_user_skills(&SyncSkillsOptions {
        package_root: None,
        home: &home,
        claude_config_dir: None,
        codex_home: None,
        state_root: Some(&state),
        env: &env,
        force: false,
    });
    assert!(outcome.errors.is_empty());
    assert!(
        outcome.updated.contains(&gemini_skills),
        "auto-sync must refresh ~/.gemini/skills"
    );
    assert_eq!(
        read_marker_version(&gemini_skills.join("pdd")),
        BUNDLED_VERSION
    );
    assert_eq!(
        read_marker_version(&gemini_skills.join("autopilot")),
        BUNDLED_VERSION
    );
    assert!(
        !gemini_skills.join("pdd-bug").exists(),
        "retired PDD-managed skill in ~/.gemini/skills must be removed"
    );
    assert_eq!(
        fs::read_to_string(gemini_skills.join("my-custom-skill/SKILL.md")).unwrap(),
        "---\nname: my-custom-skill\n---\nUser custom skill.\n"
    );
    assert!(
        fs::symlink_metadata(gemini_skills.join("pdd-setup"))
            .unwrap()
            .file_type()
            .is_symlink(),
        "developer git checkout symlink must not be touched"
    );

    // Doctor must now pass cleanly on both Antigravity roots.
    let report = doctor_in(&cwd, &home, &env);
    assert_eq!(report.checks.skills.status, "ok");
    for rel in [".gemini/skills", ".gemini/config/skills"] {
        let root_str = home.join(rel).to_string_lossy().into_owned();
        let entry = report
            .checks
            .skills
            .roots
            .iter()
            .find(|r| r.root == root_str)
            .expect("Antigravity root must appear in doctor report");
        assert_eq!(entry.status, "current");
        assert!(entry.stale_skills.is_empty());
    }

    // Downgrade ~/.gemini/skills again and verify `pdd setup --update` refreshes it too.
    write_stale_skill(&gemini_skills, "pdd", "0.1.66");
    write_stale_skill(&gemini_skills, "autopilot", "0.1.66");
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let code = run_setup(
        &RunSetupOptions {
            package_root: None,
            current_bin: None,
            cwd: &cwd,
            env: &env,
            yes: false,
            update: true,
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
    assert_eq!(code, 0);
    assert_eq!(
        read_marker_version(&gemini_skills.join("pdd")),
        BUNDLED_VERSION
    );
    assert_eq!(
        read_marker_version(&gemini_skills.join("autopilot")),
        BUNDLED_VERSION
    );
    let after_update = doctor_in(&cwd, &home, &env);
    assert_eq!(after_update.checks.skills.status, "ok");
}

#[test]
fn fresh_setup_populates_both_antigravity_roots_only_when_detected_and_dedups_symlinks() {
    // 1. Clean machine without Antigravity: neither ~/.gemini/skills nor ~/.gemini/config/skills created.
    let clean_dir = tempdir().unwrap();
    let clean_home = clean_dir.path().join("home");
    let clean_cwd = clean_dir.path().join("repo");
    fs::create_dir_all(&clean_home).unwrap();
    fs::create_dir_all(&clean_cwd).unwrap();
    let clean_env = base_env(&clean_home);

    let clean_res = setup_skills(&SetupSkillsOptions {
        package_root: None,
        cwd: &clean_cwd,
        home: &clean_home,
        claude_config_dir: None,
        codex_home: None,
        skills_dir: None,
        env: &clean_env,
    })
    .unwrap();
    assert!(clean_res.iter().all(|r| r.error.is_none()));
    assert!(!clean_home.join(".gemini/skills").exists());
    assert!(!clean_home.join(".gemini/config/skills").exists());

    // 2. Machine with Antigravity detected: doctor warns missing before setup; setup installs both; doctor ok.
    let agy_dir = tempdir().unwrap();
    let agy_home = agy_dir.path().join("home");
    let agy_cwd = agy_dir.path().join("repo");
    fs::create_dir_all(agy_home.join(".gemini/antigravity-cli")).unwrap();
    fs::create_dir_all(&agy_cwd).unwrap();
    let agy_env = base_env(&agy_home);

    let before = doctor_in(&agy_cwd, &agy_home, &agy_env);
    assert_eq!(before.checks.skills.status, "warn");
    let agy_skills_str = agy_home
        .join(".gemini/skills")
        .to_string_lossy()
        .into_owned();
    assert!(before
        .findings
        .iter()
        .any(|f| f.code == "skills-missing" && f.path.as_deref() == Some(agy_skills_str.as_str())));

    let agy_res = setup_skills(&SetupSkillsOptions {
        package_root: None,
        cwd: &agy_cwd,
        home: &agy_home,
        claude_config_dir: None,
        codex_home: None,
        skills_dir: None,
        env: &agy_env,
    })
    .unwrap();
    assert!(agy_res.iter().all(|r| r.error.is_none()));
    for rel in [".gemini/skills", ".gemini/config/skills"] {
        assert!(agy_home.join(rel).join("pdd/SKILL.md").is_file());
        assert!(agy_home.join(rel).join("autopilot/SKILL.md").is_file());
        assert_eq!(
            read_marker_version(&agy_home.join(rel).join("pdd")),
            BUNDLED_VERSION
        );
    }

    let after = doctor_in(&agy_cwd, &agy_home, &agy_env);
    assert_eq!(after.checks.skills.status, "ok");

    // 3. Symlinked ~/.gemini/config/skills -> ~/.gemini/skills is deduplicated cleanly.
    let sym_dir = tempdir().unwrap();
    let sym_home = sym_dir.path().join("home");
    let sym_cwd = sym_dir.path().join("repo");
    fs::create_dir_all(sym_home.join(".gemini/antigravity-cli")).unwrap();
    fs::create_dir_all(sym_home.join(".gemini/skills")).unwrap();
    fs::create_dir_all(sym_home.join(".gemini/config")).unwrap();
    fs::create_dir_all(&sym_cwd).unwrap();
    symlink(
        sym_home.join(".gemini/skills"),
        sym_home.join(".gemini/config/skills"),
    )
    .unwrap();
    let sym_env = base_env(&sym_home);

    let sym_res = setup_skills(&SetupSkillsOptions {
        package_root: None,
        cwd: &sym_cwd,
        home: &sym_home,
        claude_config_dir: None,
        codex_home: None,
        skills_dir: None,
        env: &sym_env,
    })
    .unwrap();
    let agy_count = sym_res.iter().filter(|r| r.agent == "Antigravity").count();
    assert_eq!(agy_count, 1, "symlinked Antigravity roots must deduplicate");
    let sym_doc = doctor_in(&sym_cwd, &sym_home, &sym_env);
    assert_eq!(sym_doc.checks.skills.status, "ok");
}

#[test]
fn find_skills_discovers_stale_skills_in_either_antigravity_root() {
    // Direction A: ~/.gemini/skills stale while ~/.gemini/config/skills is current.
    let dir_a = tempdir().unwrap();
    let home_a = dir_a.path().join("home");
    let cwd_a = dir_a.path().join("repo");
    fs::create_dir_all(&home_a).unwrap();
    fs::create_dir_all(&cwd_a).unwrap();
    let env_a = base_env(&home_a);
    seed_current_roots_with_stale_gemini_skills(&home_a, &cwd_a, &env_a);

    let rows_a = find_skills(None, &cwd_a, &home_a, None, None).unwrap();
    let gemini_a = home_a.join(".gemini/skills");
    assert!(
        rows_a
            .iter()
            .any(|r| r.found.as_deref() == Some(gemini_a.as_path())
                && r.stale.as_deref() == Some("older")),
        "find_skills must flag stale ~/.gemini/skills"
    );

    // Direction B: ~/.gemini/skills current while ~/.gemini/config/skills is stale.
    let dir_b = tempdir().unwrap();
    let home_b = dir_b.path().join("home");
    let cwd_b = dir_b.path().join("repo");
    fs::create_dir_all(home_b.join(".gemini/antigravity-cli")).unwrap();
    fs::create_dir_all(&cwd_b).unwrap();
    let env_b = base_env(&home_b);
    setup_skills(&SetupSkillsOptions {
        package_root: None,
        cwd: &cwd_b,
        home: &home_b,
        claude_config_dir: None,
        codex_home: None,
        skills_dir: None,
        env: &env_b,
    })
    .unwrap();
    let config_b = home_b.join(".gemini/config/skills");
    write_stale_skill(&config_b, "pdd", "0.1.66");
    write_stale_skill(&config_b, "autopilot", "0.1.66");

    let rows_b = find_skills(None, &cwd_b, &home_b, None, None).unwrap();
    assert!(
        rows_b
            .iter()
            .any(|r| r.found.as_deref() == Some(config_b.as_path())
                && r.stale.as_deref() == Some("older")),
        "find_skills must flag stale ~/.gemini/config/skills when ~/.gemini/skills is current"
    );

    // Direction C: ~/.gemini/skills has ONLY stale `pdd` (missing autopilot) while config/skills is current.
    let dir_c = tempdir().unwrap();
    let home_c = dir_c.path().join("home");
    let cwd_c = dir_c.path().join("repo");
    fs::create_dir_all(home_c.join(".gemini/antigravity-cli")).unwrap();
    fs::create_dir_all(&cwd_c).unwrap();
    let env_c = base_env(&home_c);
    setup_skills(&SetupSkillsOptions {
        package_root: None,
        cwd: &cwd_c,
        home: &home_c,
        claude_config_dir: None,
        codex_home: None,
        skills_dir: None,
        env: &env_c,
    })
    .unwrap();
    let gemini_c: PathBuf = home_c.join(".gemini/skills");
    fs::remove_dir_all(gemini_c.join("autopilot")).unwrap();
    write_stale_skill(&gemini_c, "pdd", "0.1.66");

    let rows_c = find_skills(None, &cwd_c, &home_c, None, None).unwrap();
    assert!(
        rows_c
            .iter()
            .any(|r| r.found.as_deref() == Some(gemini_c.as_path())
                && r.stale.as_deref() == Some("older")),
        "find_skills must flag partially-installed stale ~/.gemini/skills"
    );
}

#[test]
fn all_consumers_share_user_skill_roots_single_source_of_truth() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    let state = dir.path().join("state");
    let custom_claude = dir.path().join("custom-claude");
    let custom_codex = dir.path().join("custom-codex");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    let mut env = base_env(&home);
    env.insert(
        "CLAUDE_CONFIG_DIR".to_string(),
        custom_claude.to_string_lossy().into_owned(),
    );
    env.insert(
        "CODEX_HOME".to_string(),
        custom_codex.to_string_lossy().into_owned(),
    );

    let all_roots = user_skill_roots(&home, Some(&custom_claude), Some(&custom_codex));
    let root_paths = user_skill_root_paths(&home, Some(&custom_claude), Some(&custom_codex));
    assert_eq!(
        all_roots.len(),
        6,
        "expected Codex, Claude, Antigravity (x2), Codex legacy, and CODEX_HOME roots"
    );
    assert_eq!(
        root_paths,
        all_roots.iter().map(|r| r.path.clone()).collect::<Vec<_>>()
    );

    // Seed every single canonical user skill root with stale 0.1.66 skills + a retired PDD dir.
    for entry in &all_roots {
        write_stale_skill(&entry.path, "pdd", "0.1.66");
        write_stale_skill(&entry.path, "autopilot", "0.1.66");
        write_stale_skill(&entry.path, "pdd-bug", "0.1.39");
    }
    // Also add a cross-root retired symlink pointing into ~/.gemini/skills to verify
    // retired-skill cleanup uses the exact same canonical user roots.
    symlink(
        home.join(".gemini/skills/pdd-bug"),
        custom_claude.join("skills/pdd-merge"),
    )
    .unwrap();

    // 1. Doctor must audit and flag every single root.
    let doc_before = doctor_in(&cwd, &home, &env);
    assert_eq!(doc_before.checks.skills.status, "warn");
    for entry in &all_roots {
        let root_str = entry.path.to_string_lossy().into_owned();
        let row = doc_before
            .checks
            .skills
            .roots
            .iter()
            .find(|r| r.root == root_str)
            .unwrap_or_else(|| panic!("doctor missed root {root_str}"));
        assert_eq!(row.status, "stale", "root {root_str} must be stale");
        assert!(row.retired_skills.contains(&"pdd-bug".to_string()));
    }

    // 2. find_skills must flag every single root.
    let discovered =
        find_skills(None, &cwd, &home, Some(&custom_claude), Some(&custom_codex)).unwrap();
    for entry in &all_roots {
        assert!(
            discovered.iter().any(|r| {
                r.found.as_deref() == Some(entry.path.as_path())
                    && r.stale.as_deref() == Some("older")
                    && r.retired_skills.iter().any(|ret| ret.name == "pdd-bug")
            }),
            "find_skills missed stale/retired root {}",
            entry.path.display()
        );
    }

    // 3. sync_owned_user_skills must upgrade every single root and clean retired dirs + symlink.
    write_file(
        &state.join("skills-sync.json"),
        "{\"version\":\"0.1.66\"}\n",
    );
    let sync = sync_owned_user_skills(&SyncSkillsOptions {
        package_root: None,
        home: &home,
        claude_config_dir: Some(&custom_claude),
        codex_home: Some(&custom_codex),
        state_root: Some(&state),
        env: &env,
        force: false,
    });
    assert!(sync.errors.is_empty(), "sync errors: {:?}", sync.errors);
    for entry in &all_roots {
        assert!(
            sync.updated.contains(&entry.path),
            "sync_owned_user_skills missed {}",
            entry.path.display()
        );
        assert_eq!(
            read_marker_version(&entry.path.join("pdd")),
            BUNDLED_VERSION
        );
        assert!(
            !entry.path.join("pdd-bug").exists(),
            "retired pdd-bug should be removed from {}",
            entry.path.display()
        );
    }
    assert!(
        fs::symlink_metadata(custom_claude.join("skills/pdd-merge")).is_err(),
        "cross-root retired symlink into ~/.gemini/skills must be unlinked"
    );

    // 4. Doctor must now be completely clean across all 6 roots.
    let doc_after = doctor_in(&cwd, &home, &env);
    assert_eq!(doc_after.checks.skills.status, "ok");

    // 5. Re-staling every root and running setup_skills must refresh every single root.
    for entry in &all_roots {
        write_stale_skill(&entry.path, "pdd", "0.1.66");
    }
    let setup_res = setup_skills(&SetupSkillsOptions {
        package_root: None,
        cwd: &cwd,
        home: &home,
        claude_config_dir: Some(&custom_claude),
        codex_home: Some(&custom_codex),
        skills_dir: None,
        env: &env,
    })
    .unwrap();
    assert!(setup_res.iter().all(|r| r.error.is_none()));
    for entry in &all_roots {
        assert_eq!(
            read_marker_version(&entry.path.join("pdd")),
            BUNDLED_VERSION,
            "setup_skills missed {}",
            entry.path.display()
        );
    }
}
