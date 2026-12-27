//! Formal verification and integration tests for `pdd-setup`:
//! - Ports `test/interpreter-build.formal.test.mjs` (bounded build, format, access & response oracles)
//! - Tests `init_project`, `run_setup` marker safety, `collect_doctor_report`, and release version logic.

use pdd_setup::doctor::{collect_doctor_report, format_doctor_report, DoctorOptions};
use pdd_setup::project::{detect_project_stack, init_project, PDD_BLOCK};
use pdd_setup::release::{
    is_newer_release, parse_release_version, pick_latest_release, run_detailed_version,
    DetailedVersionPorts,
};
use pdd_setup::{run_setup, RunSetupOptions};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::Cursor;
use tempfile::tempdir;

#[cfg(unix)]
#[path = "../../test-support/executable.rs"]
mod test_executable;

const VERSION: &str = "9.8.7-fixture+local";
const ORIGIN: &str = "https://formal-metadata.invalid";
const TOKEN: &str = "FORMAL-PRIVATE-TOKEN";
const REMOTE_NOISE: &str = "FORMAL-PRIVATE-REMOTE\x1b[31m";
const SHA: &str = "abcdef0123456789abcdef0123456789abcdef01";

fn expected_build_safe(val: &Value) -> bool {
    val.as_str()
        .is_some_and(|s| s.len() == 40 && s.bytes().all(|b| b.is_ascii_hexdigit()))
}

fn expected_list_display(val: Option<&Value>) -> String {
    let Some(arr) = val.and_then(Value::as_array) else {
        return "unknown".to_string();
    };
    if arr.len() > 32 {
        return "unknown".to_string();
    }
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let Some(id) = item.as_str() else {
            return "unknown".to_string();
        };
        let Some(tail) = id.strip_prefix("prompt-runtime.") else {
            return "unknown".to_string();
        };
        if tail.is_empty() || tail.len() > 128 {
            return "unknown".to_string();
        }
        let first = tail.as_bytes()[0];
        if !(first.is_ascii_lowercase() || first.is_ascii_digit()) {
            return "unknown".to_string();
        }
        if !tail.bytes().all(|b| {
            b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'.' | b'_' | b'-')
        }) {
            return "unknown".to_string();
        }
        out.push(id);
    }
    if out.is_empty() {
        "none".to_string()
    } else {
        out.join(", ")
    }
}

fn check_oracle(status: u16, body: &str) {
    let mut env = BTreeMap::new();
    env.insert("PDD_RUNTIME_URL".to_string(), ORIGIN.to_string());
    let read_tok = |_: &BTreeMap<String, String>| Some(TOKEN.to_string());
    let body_owned = body.to_string();
    let get_meta = move |_: &str, _: &str| Some((status, body_owned.clone()));
    let ports = DetailedVersionPorts {
        read_token: Some(&read_tok),
        get_metadata: Some(&get_meta),
    };
    let actual = run_detailed_version(VERSION, &env, &ports);
    assert_eq!(actual.exit_code, 0);
    assert_eq!(actual.stderr, "");
    assert!(!actual.stdout.contains(TOKEN));
    assert!(!actual.stdout.contains("FORMAL-PRIVATE-REMOTE"));
    for ch in actual.stdout.chars() {
        let c = ch as u32;
        assert!(
            ch == '\n' || (c >= 32 && c != 127 && !(128..=159).contains(&c)),
            "terminal control char in stdout: {:?}",
            actual.stdout
        );
    }

    let mut lines = vec![format!("PDD CLI: {VERSION}")];
    let parsed: Option<Value> = if status == 200 {
        serde_json::from_str(body).ok()
    } else {
        None
    };
    let ok_sha = parsed
        .as_ref()
        .and_then(Value::as_object)
        .and_then(|o| o.get("engine_sha"))
        .filter(|v| expected_build_safe(v))
        .and_then(Value::as_str);
    if let Some(sha) = ok_sha {
        lines.push(format!(
            "PDD interpreter: {}",
            &sha.to_ascii_lowercase()[..8]
        ));
        let fmts = parsed.as_ref().and_then(|v| v.get("formats"));
        lines.push(format!(
            "Interface formats: {}",
            expected_list_display(fmts.and_then(|f| f.get("interface")))
        ));
        lines.push(format!(
            "Test formats: {}",
            expected_list_display(fmts.and_then(|f| f.get("test")))
        ));
        lines.push(format!(
            "App-map formats: {}",
            expected_list_display(fmts.and_then(|f| f.get("app_map")))
        ));
    } else {
        lines.push("PDD interpreter: unknown".to_string());
    }
    let expected_stdout = format!("{}\n", lines.join("\n"));
    assert_eq!(actual.stdout, expected_stdout, "body={body}");
}

#[test]
fn formal_interpreter_build_oracle_builds_formats_and_statuses() {
    let chars: Vec<char> = (0u8..128)
        .map(char::from)
        .chain(['\u{0085}', 'é', '\u{2028}', '\u{2029}'])
        .collect();

    // Build SHA boundary positions + lengths 0..=42 + nonstrings
    let baseline = "a".repeat(40);
    for pos in [0usize, 1, 19, 39] {
        for &ch in &chars {
            let mut s = baseline.clone();
            let mut out = String::new();
            for (i, orig) in s.chars().enumerate() {
                out.push(if i == pos { ch } else { orig });
            }
            s = out;
            let body =
                json!({ "engine_sha": s, "formats": {}, "message": REMOTE_NOISE }).to_string();
            check_oracle(200, &body);
        }
    }
    for len in 0..=42 {
        let body = json!({ "engine_sha": "a".repeat(len), "formats": {} }).to_string();
        check_oracle(200, &body);
    }
    check_oracle(
        200,
        &json!({ "engine_sha": SHA, "formats": {} }).to_string(),
    );
    check_oracle(
        200,
        &json!({ "engine_sha": SHA.to_ascii_uppercase(), "formats": {} }).to_string(),
    );
    for non_str in [
        json!(null),
        json!(false),
        json!(40),
        json!({}),
        json!([SHA]),
    ] {
        check_oracle(
            200,
            &json!({ "engine_sha": non_str, "formats": {} }).to_string(),
        );
    }

    // Format ID boundaries, counts 0/1/32/33, poisoned items, 4^3 independent slots
    let field_states = [
        None,
        Some(json!([])),
        Some(json!(["prompt-runtime.z", "prompt-runtime.a"])),
        Some(json!(["prompt-runtime.a\n"])),
    ];
    for f1 in &field_states {
        for f2 in &field_states {
            for f3 in &field_states {
                let mut fmts = serde_json::Map::new();
                if let Some(v) = f1 {
                    fmts.insert("interface".to_string(), v.clone());
                }
                if let Some(v) = f2 {
                    fmts.insert("test".to_string(), v.clone());
                }
                if let Some(v) = f3 {
                    fmts.insert("app_map".to_string(), v.clone());
                }
                let body = json!({ "engine_sha": SHA, "formats": fmts }).to_string();
                check_oracle(200, &body);
            }
        }
    }
    for cnt in [0usize, 1, 32, 33] {
        let list: Vec<String> = (0..cnt)
            .map(|i| format!("prompt-runtime.fmt-{i}"))
            .collect();
        let body = json!({ "engine_sha": SHA, "formats": { "interface": list, "test": [], "app_map": [] } }).to_string();
        check_oracle(200, &body);
    }

    // HTTP statuses 100..=599 + malformed JSON
    let good_body =
        json!({ "engine_sha": SHA, "formats": { "interface": [], "test": [], "app_map": [] } })
            .to_string();
    for status in 100u16..=599 {
        check_oracle(status, &good_body);
    }
    for bad in ["", "{", "not-json", "[]", "null", "{} {}"] {
        check_oracle(200, bad);
    }
}

#[test]
fn setup_init_doctor_and_release_helpers_work_cleanly() {
    assert_eq!(parse_release_version("v0.1.53"), Some("0.1.53".to_string()));
    assert!(is_newer_release("0.1.53", "0.1.52"));
    assert!(!is_newer_release("0.1.52", "0.1.52"));
    let picked =
        pick_latest_release(&json!({ "tag_name": "v0.2.0", "prerelease": false, "draft": false }))
            .unwrap();
    assert_eq!(picked.version, "0.2.0");

    // `pdd init` idempotence & stack detection
    let repo = tempdir().unwrap();
    fs::write(repo.path().join("Cargo.toml"), "[package]\nname=\"demo\"\n").unwrap();
    let stack = detect_project_stack(repo.path());
    assert_eq!(stack.language.as_deref(), Some("rust"));
    assert_eq!(stack.test_command.as_deref(), Some("cargo test"));

    let first = init_project(repo.path()).unwrap();
    assert!(first.changed);
    let content = fs::read_to_string(&first.file).unwrap();
    assert!(content.contains(PDD_BLOCK));
    let second = init_project(repo.path()).unwrap();
    assert!(!second.changed);

    // `pdd setup --skills-dir` installs marked skill cleanly
    let home = tempdir().unwrap();
    let custom_skills = home.path().join("my-skills");
    let fake_bin = home.path().join("bin");
    fs::create_dir_all(&fake_bin).unwrap();
    #[cfg(unix)]
    {
        for (name, body) in [
            ("git", "#!/bin/sh\nexit 0\n"),
            ("node", "#!/bin/sh\necho v22.16.0\n"),
        ] {
            test_executable::write_executable(&fake_bin.join(name), body, 0o755);
        }
    }
    let mut env = BTreeMap::new();
    env.insert(
        "HOME".to_string(),
        home.path().to_string_lossy().into_owned(),
    );
    env.insert("PATH".to_string(), fake_bin.to_string_lossy().into_owned());
    env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let code = run_setup(
        &RunSetupOptions {
            package_root: None,
            current_bin: None,
            cwd: repo.path(),
            env: &env,
            yes: true,
            update: false,
            interactive: false,
            skills_dir: Some(&custom_skills.to_string_lossy()),
            skip_host_warnings: true,
            agents: &[],
            prompt_space: false,
        },
        Cursor::new(Vec::<u8>::new()),
        &mut stdout,
        &mut stderr,
    );
    assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&stderr));
    assert!(custom_skills.join("pdd/SKILL.md").exists());
    assert!(custom_skills.join("pdd/.pdd-skill.json").exists());

    // `pdd doctor` produces valid `pdd.doctor.v1` report
    let report = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: None,
        cwd: repo.path(),
        env: &env,
        home: Some(home.path()),
        json: true,
        check_login_shells: false,
        probe_timeout_ms: Some(1_000),
        node_version: Some("v22.16.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(Some(1000)),
        spawn_override: None,
        hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
        cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
    });
    assert_eq!(report.schema_version, "pdd.doctor.v1");
    let formatted = format_doctor_report(&report, Some(&home.path().to_string_lossy()));
    assert!(formatted.contains("pdd doctor"));
}

#[test]
fn doctor_detects_stale_repo_and_global_blocks_without_mutating_files() {
    let home = tempfile::tempdir().unwrap();
    let repo = tempfile::tempdir().unwrap();

    let stale_repo = concat!(
        "# Repo rules above\n\n",
        "<!-- pdd:start -->\n",
        "Run `pdd run` or `pdd workflow run` and follow `RUNBOOK.md` with `/pdd-prompting`.\n",
        "<!-- pdd:end -->\n\n",
        "# Repo rules below\n",
    );
    let stale_repo_claude = concat!(
        "# Claude repo notes\n\n",
        "<!-- pdd:start -->\n",
        "Old canonical block text without retired tokens.\n",
        "<!-- pdd:end -->\n",
    );
    let stale_codex = concat!(
        "# Global Codex header\n\n",
        "<!-- pdd:start -->\n",
        "Use `$pdd-feature` and `pdd run`.\n",
        "<!-- pdd:end -->\n\n",
        "# Global Codex footer\n",
    );
    let stale_agents = concat!(
        "# Shared global agents\n\n",
        "<!-- pdd:start -->\n",
        "Read `RUNBOOK.md`.\n",
        "<!-- pdd:end -->\n",
    );
    let stale_home_agents = concat!(
        "# Home AGENTS\n\n",
        "<!-- pdd:start -->\n",
        "Run `pdd workflow run`.\n",
        "<!-- pdd:end -->\n",
    );

    fs::write(repo.path().join("AGENTS.md"), stale_repo).unwrap();
    fs::write(repo.path().join("CLAUDE.md"), stale_repo_claude).unwrap();
    fs::create_dir_all(home.path().join(".codex")).unwrap();
    fs::write(home.path().join(".codex/AGENTS.md"), stale_codex).unwrap();
    fs::create_dir_all(home.path().join(".agents")).unwrap();
    fs::write(home.path().join(".agents/AGENTS.md"), stale_agents).unwrap();
    fs::write(home.path().join("AGENTS.md"), stale_home_agents).unwrap();

    let mut env = BTreeMap::new();
    env.insert(
        "HOME".to_string(),
        home.path().to_string_lossy().into_owned(),
    );
    env.insert("PATH".to_string(), String::new());

    let report = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: None,
        cwd: repo.path(),
        env: &env,
        home: Some(home.path()),
        json: false,
        check_login_shells: false,
        probe_timeout_ms: Some(1_000),
        node_version: Some("v22.16.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(Some(1000)),
        spawn_override: None,
        hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
        cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
    });

    assert_eq!(report.checks.instructions.status, "warn");
    assert!(!report.ok);
    assert_eq!(report.exit_code, 1);

    let inst_findings: Vec<_> = report
        .findings
        .iter()
        .filter(|f| f.check == "instructions")
        .collect();
    assert_eq!(inst_findings.len(), 5, "{inst_findings:?}");
    assert!(inst_findings.iter().all(|f| f.code == "stale-pdd-block"));

    let repo_agents_finding = inst_findings
        .iter()
        .find(|f| f.path.as_deref() == Some(&repo.path().join("AGENTS.md").to_string_lossy()))
        .expect("repo AGENTS.md finding");
    assert_eq!(repo_agents_finding.remediation.as_deref(), Some("pdd init"));
    for token in ["pdd run", "pdd workflow run", "RUNBOOK.md", "pdd-prompting"] {
        assert!(
            repo_agents_finding.message.contains(token),
            "missing {token} in {}",
            repo_agents_finding.message
        );
    }

    let codex_finding = inst_findings
        .iter()
        .find(|f| {
            f.path.as_deref() == Some(&home.path().join(".codex/AGENTS.md").to_string_lossy())
        })
        .expect("global codex AGENTS.md finding");
    assert_eq!(codex_finding.remediation.as_deref(), Some("pdd setup"));
    assert!(codex_finding.message.contains("pdd-feature"));

    let formatted = format_doctor_report(&report, Some(&home.path().to_string_lossy()));
    assert!(formatted.contains("⚠ Instructions"), "{formatted}");
    assert!(formatted.contains("fix: pdd init"), "{formatted}");
    assert!(formatted.contains("fix: pdd setup"), "{formatted}");
    assert!(formatted.contains("~/.codex/AGENTS.md"), "{formatted}");
    assert!(formatted.contains("~/.agents/AGENTS.md"), "{formatted}");
    assert!(formatted.contains("~/AGENTS.md"), "{formatted}");

    // Strictly read-only: every file must be untouched byte-for-byte.
    assert_eq!(
        fs::read_to_string(repo.path().join("AGENTS.md")).unwrap(),
        stale_repo
    );
    assert_eq!(
        fs::read_to_string(repo.path().join("CLAUDE.md")).unwrap(),
        stale_repo_claude
    );
    assert_eq!(
        fs::read_to_string(home.path().join(".codex/AGENTS.md")).unwrap(),
        stale_codex
    );
    assert_eq!(
        fs::read_to_string(home.path().join(".agents/AGENTS.md")).unwrap(),
        stale_agents
    );
    assert_eq!(
        fs::read_to_string(home.path().join("AGENTS.md")).unwrap(),
        stale_home_agents
    );
}

#[test]
fn doctor_passes_on_current_blocks_and_flags_malformed_markers() {
    let home = tempfile::tempdir().unwrap();
    let repo = tempfile::tempdir().unwrap();

    // Current CRLF block in repo + user prose with retired command outside markers.
    let current_crlf = format!(
        "# Notes mentioning pdd run outside markers\r\n\r\n{}\r\n",
        PDD_BLOCK.replace('\n', "\r\n")
    );
    fs::write(repo.path().join("AGENTS.md"), &current_crlf).unwrap();
    // Global file with no markers at all, even mentioning RUNBOOK.md.
    fs::create_dir_all(home.path().join(".codex")).unwrap();
    fs::write(
        home.path().join(".codex/AGENTS.md"),
        "# Custom Codex notes mentioning RUNBOOK.md and pdd run\n",
    )
    .unwrap();

    let mut env = BTreeMap::new();
    env.insert(
        "HOME".to_string(),
        home.path().to_string_lossy().into_owned(),
    );
    env.insert("PATH".to_string(), String::new());

    let clean = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: None,
        cwd: repo.path(),
        env: &env,
        home: Some(home.path()),
        json: false,
        check_login_shells: false,
        probe_timeout_ms: Some(1_000),
        node_version: Some("v22.16.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(Some(1000)),
        spawn_override: None,
        hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
        cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
    });
    assert_eq!(clean.checks.instructions.status, "ok");
    assert_eq!(clean.checks.instructions.files.len(), 1);
    assert!(clean.findings.iter().all(|f| f.check != "instructions"));

    // Malformed markers must produce malformed-pdd-block.
    fs::write(
        repo.path().join("AGENTS.md"),
        "# Broken\n<!-- pdd:start -->\nunterminated\n",
    )
    .unwrap();
    let broken = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: None,
        cwd: repo.path(),
        env: &env,
        home: Some(home.path()),
        json: false,
        check_login_shells: false,
        probe_timeout_ms: Some(1_000),
        node_version: Some("v22.16.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(Some(1000)),
        spawn_override: None,
        hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
        cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
    });
    assert_eq!(broken.checks.instructions.status, "warn");
    assert!(broken
        .findings
        .iter()
        .any(|f| f.check == "instructions" && f.code == "malformed-pdd-block"));
}

#[test]
fn setup_update_and_skill_sync_auto_refresh_stale_global_blocks_without_touching_repo() {
    use pdd_setup::project::sync_owned_user_skills_and_global_blocks;
    use pdd_setup::skills::SyncSkillsOptions;

    let home = tempfile::tempdir().unwrap();
    let state = tempfile::tempdir().unwrap();
    let repo = tempfile::tempdir().unwrap();

    let stale_repo = "# Repo custom above\n\n<!-- pdd:start -->\nUse pdd run.\n<!-- pdd:end -->\n\n# Repo custom below\n";
    let stale_codex = "# Codex custom above\n\n<!-- pdd:start -->\nUse pdd run and pdd-prompting.\n<!-- pdd:end -->\n\n# Codex custom below\n";
    let stale_agents = "# Agents custom above\n\n<!-- pdd:start -->\nCheck RUNBOOK.md.\n<!-- pdd:end -->\n\n# Agents custom below\n";
    let unmarked_gemini = "# Gemini personal notes only\n";

    fs::write(repo.path().join("AGENTS.md"), stale_repo).unwrap();
    fs::create_dir_all(home.path().join(".codex")).unwrap();
    fs::write(home.path().join(".codex/AGENTS.md"), stale_codex).unwrap();
    fs::create_dir_all(home.path().join(".agents")).unwrap();
    fs::write(home.path().join(".agents/AGENTS.md"), stale_agents).unwrap();
    fs::create_dir_all(home.path().join(".gemini")).unwrap();
    fs::write(home.path().join(".gemini/GEMINI.md"), unmarked_gemini).unwrap();

    let mut env = BTreeMap::new();
    env.insert(
        "HOME".to_string(),
        home.path().to_string_lossy().into_owned(),
    );
    env.insert("PATH".to_string(), String::new());
    env.insert("PDD_SETUP_NO_INSTALL".to_string(), "1".to_string());

    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let code = run_setup(
        &RunSetupOptions {
            package_root: None,
            current_bin: None,
            cwd: repo.path(),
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
    assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&stderr));

    // Global stale blocks refreshed ONLY inside markers; surrounding text preserved verbatim.
    assert_eq!(
        fs::read_to_string(home.path().join(".codex/AGENTS.md")).unwrap(),
        format!("# Codex custom above\n\n{PDD_BLOCK}\n\n# Codex custom below\n")
    );
    assert_eq!(
        fs::read_to_string(home.path().join(".agents/AGENTS.md")).unwrap(),
        format!("# Agents custom above\n\n{PDD_BLOCK}\n\n# Agents custom below\n")
    );
    // Unmarked file and absent undetected agent files stay untouched.
    assert_eq!(
        fs::read_to_string(home.path().join(".gemini/GEMINI.md")).unwrap(),
        unmarked_gemini
    );
    assert!(!home.path().join(".claude/CLAUDE.md").exists());
    // Repository file is NEVER mutated by setup!
    assert_eq!(
        fs::read_to_string(repo.path().join("AGENTS.md")).unwrap(),
        stale_repo
    );

    // Now test skill auto-sync refreshing a stale global block on a version pass.
    fs::write(home.path().join(".codex/AGENTS.md"), stale_codex).unwrap();
    let sync = sync_owned_user_skills_and_global_blocks(&SyncSkillsOptions {
        package_root: None,
        home: home.path(),
        claude_config_dir: None,
        codex_home: None,
        state_root: Some(state.path()),
        env: &env,
        force: false,
    });
    assert_eq!(
        sync.updated_instructions,
        vec![home.path().join(".codex/AGENTS.md")]
    );
    assert_eq!(
        fs::read_to_string(home.path().join(".codex/AGENTS.md")).unwrap(),
        format!("# Codex custom above\n\n{PDD_BLOCK}\n\n# Codex custom below\n")
    );
    assert_eq!(
        fs::read_to_string(repo.path().join("AGENTS.md")).unwrap(),
        stale_repo
    );
}

#[test]
fn refresh_global_blocks_skips_git_repo_symlinks_preserves_dotfiles_crlf_and_handles_overrides_and_skew(
) {
    use pdd_setup::project::{
        inspect_pdd_blocks, refresh_existing_global_pdd_blocks,
        sync_owned_user_skills_and_global_blocks, BlockScope, InspectedBlockStatus,
    };
    use pdd_setup::skills::SyncSkillsOptions;

    let tmp = tempfile::tempdir().unwrap();
    let home = tmp.path().join("home");
    let repo = tmp.path().join("repo");
    let dotfiles = tmp.path().join("dotfiles");
    let codex_home = tmp.path().join("custom-codex");
    let claude_dir = tmp.path().join("custom-claude");
    fs::create_dir_all(home.join(".codex")).unwrap();
    fs::create_dir_all(&repo).unwrap();
    let git_init = std::process::Command::new("git")
        .args(["init", "-q"])
        .current_dir(&repo)
        .status()
        .unwrap();
    assert!(git_init.success(), "git init failed");
    fs::create_dir_all(repo.join("nested/sub")).unwrap();
    fs::create_dir_all(&dotfiles).unwrap();
    fs::create_dir_all(&codex_home).unwrap();
    fs::create_dir_all(&claude_dir).unwrap();

    let stale_repo = "# Repo\n<!-- pdd:start -->\nUse pdd run.\n<!-- pdd:end -->\n";
    fs::write(repo.join("AGENTS.md"), stale_repo).unwrap();

    // Symlink from ~/.codex/AGENTS.md -> repo/AGENTS.md MUST NEVER be mutated by global refresh!
    #[cfg(unix)]
    std::os::unix::fs::symlink(repo.join("AGENTS.md"), home.join(".codex/AGENTS.md")).unwrap();

    // Non-Git dotfile symlink with CRLF endings MUST be refreshed through symlink preserving CRLF and link!
    let stale_dotfile_crlf = "# Dotfiles header\r\n\r\n<!-- pdd:start -->\r\nUse pdd run.\r\n<!-- pdd:end -->\r\n\r\n# Dotfiles footer\r\n";
    fs::write(dotfiles.join("AGENTS.md"), stale_dotfile_crlf).unwrap();
    #[cfg(unix)]
    std::os::unix::fs::symlink(dotfiles.join("AGENTS.md"), codex_home.join("AGENTS.md")).unwrap();
    #[cfg(not(unix))]
    fs::write(codex_home.join("AGENTS.md"), stale_dotfile_crlf).unwrap();

    // CLAUDE_CONFIG_DIR override with malformed markers MUST report error without corrupting file.
    let malformed = "# Custom\n<!-- pdd:start -->\nunclosed\n";
    fs::write(claude_dir.join("CLAUDE.md"), malformed).unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "CODEX_HOME".to_string(),
        codex_home.to_string_lossy().into_owned(),
    );
    env.insert(
        "CLAUDE_CONFIG_DIR".to_string(),
        claude_dir.to_string_lossy().into_owned(),
    );

    // Running `inspect_pdd_blocks` from a non-Git global config dir (`codex_home`) classifies as Global (`pdd setup`).
    let from_codex = inspect_pdd_blocks(&codex_home, &home, &env);
    let codex_item = from_codex
        .iter()
        .find(|i| i.path == codex_home.join("AGENTS.md"))
        .expect("codex_home AGENTS.md inspected");
    assert_eq!(codex_item.scope, BlockScope::Global);
    assert_eq!(codex_item.status, InspectedBlockStatus::Stale);
    assert_eq!(codex_item.remediation.as_deref(), Some("pdd setup"));
    // Symlink from ~/.codex/AGENTS.md into a Git repo is NOT reported as a global target (no dead-end `pdd setup` loop).
    assert!(
        from_codex
            .iter()
            .all(|i| i.path != home.join(".codex/AGENTS.md")),
        "repo-symlinked global target should not emit global `pdd setup` finding: {from_codex:?}"
    );

    // Running `inspect_pdd_blocks` from a Git repo subdir (`repo/nested/sub`) classifies repo AGENTS.md as Repo.
    let from_sub = inspect_pdd_blocks(&repo.join("nested/sub"), &home, &env);
    let repo_item = from_sub
        .iter()
        .find(|i| i.path == repo.join("AGENTS.md"))
        .expect("repo AGENTS.md inspected from subdir");
    assert_eq!(repo_item.scope, BlockScope::Repo);
    assert_eq!(repo_item.remediation.as_deref(), Some("pdd init"));

    // Refresh existing global blocks:
    // - repo symlink MUST be skipped (repo untouched!)
    // - dotfile symlink MUST be refreshed with CRLF preserved and symlink intact
    // - malformed CLAUDE.md MUST report error and stay untouched
    let outcome = refresh_existing_global_pdd_blocks(&home, &env);
    assert_eq!(outcome.updated_files, vec![codex_home.join("AGENTS.md")]);
    assert_eq!(outcome.errors.len(), 1);
    assert_eq!(outcome.errors[0].path, claude_dir.join("CLAUDE.md"));
    assert_eq!(
        fs::read_to_string(repo.join("AGENTS.md")).unwrap(),
        stale_repo
    );
    assert_eq!(
        fs::read_to_string(claude_dir.join("CLAUDE.md")).unwrap(),
        malformed
    );
    let expected_crlf = format!(
        "# Dotfiles header\r\n\r\n{}\r\n\r\n# Dotfiles footer\r\n",
        PDD_BLOCK.replace('\n', "\r\n")
    );
    assert_eq!(
        fs::read_to_string(codex_home.join("AGENTS.md")).unwrap(),
        expected_crlf
    );
    #[cfg(unix)]
    assert!(fs::symlink_metadata(codex_home.join("AGENTS.md"))
        .unwrap()
        .file_type()
        .is_symlink());

    // Nested $HOME inside a parent Git repo: ~/AGENTS.md MUST NOT be treated as a global target.
    let nested_home = repo.join("nested/home");
    fs::create_dir_all(&nested_home).unwrap();
    fs::write(nested_home.join("AGENTS.md"), stale_repo).unwrap();
    let nested_env = BTreeMap::from([(
        "HOME".to_string(),
        nested_home.to_string_lossy().into_owned(),
    )]);
    let nested_refresh = refresh_existing_global_pdd_blocks(&nested_home, &nested_env);
    assert!(nested_refresh.updated_files.is_empty());
    assert_eq!(
        fs::read_to_string(nested_home.join("AGENTS.md")).unwrap(),
        stale_repo
    );

    // `sync_owned_user_skills` with owned skill root:
    // 1) When a strictly newer skill (`9.9.9`) is installed, global block MUST NOT be downgraded.
    let skew_home = tmp.path().join("skew-home");
    let skew_state = tmp.path().join("skew-state");
    fs::create_dir_all(skew_home.join(".agents/skills/pdd")).unwrap();
    fs::create_dir_all(skew_home.join(".codex")).unwrap();
    fs::write(
        skew_home.join(".agents/skills/pdd/SKILL.md"),
        "---\nname: pdd\nmetadata:\n  pdd-skills: 9.9.9\n---\nnewer\n",
    )
    .unwrap();
    let newer_block = "# Keep newer\n<!-- pdd:start -->\nNewer future block.\n<!-- pdd:end -->\n";
    fs::write(skew_home.join(".codex/AGENTS.md"), newer_block).unwrap();
    let skew_env = BTreeMap::from([("HOME".to_string(), skew_home.to_string_lossy().into_owned())]);
    let skew_sync = sync_owned_user_skills_and_global_blocks(&SyncSkillsOptions {
        package_root: None,
        home: &skew_home,
        claude_config_dir: None,
        codex_home: None,
        state_root: Some(&skew_state),
        env: &skew_env,
        force: true,
    });
    assert!(!skew_sync.newer_skills.is_empty());
    assert!(skew_sync.updated_instructions.is_empty());
    assert_eq!(
        fs::read_to_string(skew_home.join(".codex/AGENTS.md")).unwrap(),
        newer_block
    );

    // 2) When an older owned skill (`0.1.0`) is upgraded, stale global block IS refreshed too.
    fs::write(
        skew_home.join(".agents/skills/pdd/SKILL.md"),
        "---\nname: pdd\nmetadata:\n  pdd-skills: 0.1.0\n---\nolder\n",
    )
    .unwrap();
    let upgrade_sync = sync_owned_user_skills_and_global_blocks(&SyncSkillsOptions {
        package_root: None,
        home: &skew_home,
        claude_config_dir: None,
        codex_home: None,
        state_root: Some(&skew_state),
        env: &skew_env,
        force: true,
    });
    assert!(!upgrade_sync.updated.is_empty());
    assert_eq!(
        upgrade_sync.updated_instructions,
        vec![skew_home.join(".codex/AGENTS.md")]
    );
    assert_eq!(
        fs::read_to_string(skew_home.join(".codex/AGENTS.md")).unwrap(),
        format!("# Keep newer\n{PDD_BLOCK}\n")
    );
}
