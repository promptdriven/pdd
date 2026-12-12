use pdd_setup::project::{apply_global_prompt_space_default, PDD_BLOCK};
use pdd_setup::{
    prereq_install_command_for, run_setup_with_cloud_status, CloudAccessStatus, RunSetupOptions,
    SetupHooks,
};
use std::collections::BTreeMap;
use std::fs;
use std::io::Cursor;
use std::path::Path;
use tempfile::tempdir;

fn make_exec(path: &Path, body: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, body).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }
}

#[test]
fn prereq_install_commands_handle_linux_root_nonroot_and_macos() {
    // Linux root with apt: omits sudo, sets DEBIAN_FRONTEND=noninteractive, NodeSource setup_22.x, gh keyring fallback.
    let (p_git, a_git) =
        prereq_install_command_for("git", "linux", true, true, false, false, false).unwrap();
    assert_eq!(p_git, "sh");
    assert!(
        !a_git[1].contains("sudo"),
        "root must omit sudo: {:?}",
        a_git
    );
    assert!(a_git[1].contains("DEBIAN_FRONTEND=noninteractive"));

    let (_, a_node) =
        prereq_install_command_for("node", "linux", true, true, false, false, false).unwrap();
    assert!(!a_node[1].contains("sudo"));
    assert!(a_node[1].contains("https://deb.nodesource.com/setup_22.x"));
    assert!(a_node[1].contains("DEBIAN_FRONTEND=noninteractive"));

    let (_, a_gh) =
        prereq_install_command_for("gh", "linux", true, true, false, false, false).unwrap();
    assert!(!a_gh[1].contains("sudo"));
    assert!(a_gh[1].contains("apt-cache show gh"));
    assert!(a_gh[1].contains("githubcli-archive-keyring.gpg"));

    // Linux non-root with apt: uses sudo + DEBIAN_FRONTEND=noninteractive.
    let (_, a_git_user) =
        prereq_install_command_for("git", "linux", false, true, false, false, false).unwrap();
    assert!(a_git_user[1].contains("sudo env DEBIAN_FRONTEND=noninteractive"));

    // macOS with Homebrew.
    assert_eq!(
        prereq_install_command_for("git", "macos", false, false, false, true, false),
        Some(("brew".into(), vec!["install".into(), "git".into()]))
    );
    assert_eq!(
        prereq_install_command_for("node", "macos", false, false, false, true, false),
        Some(("brew".into(), vec!["install".into(), "node".into()]))
    );
    assert_eq!(
        prereq_install_command_for("gh", "macos", false, false, false, true, false),
        Some(("brew".into(), vec!["install".into(), "gh".into()]))
    );
}

#[cfg(unix)]
#[test]
fn interactive_guided_wizard_installs_missing_prereqs_agent_and_writes_global_prompt_space_only_for_installed_agents(
) {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let cwd = tmp.path().join("work");
    let bin = tmp.path().join("bin");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();
    fs::create_dir_all(&bin).unwrap();

    // Seed an empty ~/.claude directory (e.g., stray dir) with NO Claude Code installed —
    // must NEVER cause ~/.claude/skills, ~/.claude.json, or ~/.claude/CLAUDE.md to be created!
    fs::create_dir_all(home.join(".claude")).unwrap();

    // Seed apt-get (Linux) or brew (macOS) plus npm so Step 1 and Step 3 guided installers trigger.
    make_exec(&bin.join("apt-get"), "#!/bin/sh\nexit 0\n");
    make_exec(&bin.join("brew"), "#!/bin/sh\nexit 0\n");
    make_exec(&bin.join("npm"), "#!/bin/sh\nexit 0\n");
    // Simulate Python-installed user with Node 18 (< 22.16.0), no git, no gh, no coding agent.
    make_exec(&bin.join("node"), "#!/bin/sh\necho v18.20.0\n");
    // Existing user rules in ~/.codex/AGENTS.md must be preserved around the managed block.
    fs::create_dir_all(home.join(".codex")).unwrap();
    fs::write(
        home.join(".codex/AGENTS.md"),
        "# My Personal Codex Rules\nKeep diffs small.\n",
    )
    .unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert("PATH".to_string(), bin.to_string_lossy().into_owned());

    let bin_for_cmd = bin.clone();
    let home_for_cmd = home.clone();
    let mut ran_commands: Vec<(String, Vec<String>)> = Vec::new();
    let mut run_cmd = |prog: &str,
                       args: &[String],
                       _cwd: &Path,
                       _env: &BTreeMap<String, String>,
                       _out: &mut Vec<u8>|
     -> bool {
        ran_commands.push((prog.to_string(), args.to_vec()));
        let joined = format!("{prog} {}", args.join(" "));
        if joined.contains(" git") || args.last().map(String::as_str) == Some("git") {
            make_exec(
                &bin_for_cmd.join("git"),
                "#!/bin/sh\necho 'git version 2.45.0'\n",
            );
            return true;
        }
        if joined.contains("setup_22.x") || args.last().map(String::as_str) == Some("node") {
            make_exec(&bin_for_cmd.join("node"), "#!/bin/sh\necho v22.18.0\n");
            return true;
        }
        if joined.contains("install -y -qq gh") || args.last().map(String::as_str) == Some("gh") {
            make_exec(
                    &bin_for_cmd.join("gh"),
                    "#!/bin/sh\nif [ \"$1\" = \"auth\" ] && [ \"$2\" = \"token\" ]; then echo gho_mock_token; exit 0; fi\nexit 0\n",
                );
            return true;
        }
        if prog == "gh" && args == ["auth", "login"] {
            fs::create_dir_all(home_for_cmd.join(".config/gh")).unwrap();
            fs::write(
                home_for_cmd.join(".config/gh/hosts.yml"),
                "github.com:\n  user: dev\n",
            )
            .unwrap();
            return true;
        }
        if prog == "npm" && args.iter().any(|a| a == "@openai/codex") {
            make_exec(&bin_for_cmd.join("codex"), "#!/bin/sh\nexit 0\n");
            return true;
        }
        false
    };

    let mut cloud_hook = |_stdin: &mut Cursor<Vec<u8>>, out: &mut Vec<u8>| {
        use std::io::Write;
        let _ = writeln!(out, "  ✓ Prompt Interpreter access active.");
        CloudAccessStatus::Approved
    };

    let mut staged_node_ok: Option<bool> = None;
    let mut stage_rc = |node_ok: bool, out: &mut Vec<u8>| -> bool {
        use std::io::Write;
        staged_node_ok = Some(node_ok);
        let _ = writeln!(
            out,
            "  ✓ Pre-staged @promptdriven/runtime-client@0.2.0 (managed)."
        );
        node_ok
    };

    let mut accounts_seen_providers: Vec<String> = Vec::new();
    let mut accounts_hook = |cloud_active: bool,
                             providers: &[&str],
                             _stdin: &mut Cursor<Vec<u8>>,
                             out: &mut Vec<u8>| {
        use std::io::Write;
        assert!(cloud_active);
        accounts_seen_providers = providers.iter().map(|s| (*s).to_string()).collect();
        let _ = writeln!(out, "  ✓ Codex: 1 account(s) connected (auto-rotate: on)");
    };

    // Interactive replies in exact step order:
    // 1. Install git now? [Y/n] -> "" (Yes)
    // 2. Upgrade to Node.js 22 now? [Y/n] -> "y"
    // 3. Install GitHub CLI (gh) now? [Y/n] -> "" (Yes)
    // 4. Sign in with gh auth login now? [Y/n] -> "" (Yes)
    // 5. No coding agent CLI found. Install one now? [Y/n] -> "y"
    // 6. Choose [1-4]: -> "1" (Codex)
    // 7. Register PDD MCP tools in this 1 config? [y/N/d] -> "y"
    // 8. Start in Prompt Space by default in Codex? [Y/n] -> "" (Yes)
    let replies = "\ny\n\n\ny\n1\ny\n\n";
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let code = run_setup_with_cloud_status(
        &RunSetupOptions {
            package_root: None,
            current_bin: Some(tmp.path().join("pdd").as_path()),
            cwd: &cwd,
            env: &env,
            yes: false,
            update: false,
            interactive: true,
            skills_dir: None,
            skip_host_warnings: true,
        },
        SetupHooks {
            check_cloud_access: None,
            stage_runtime_client: Some(&mut stage_rc),
            setup_accounts: Some(&mut accounts_hook),
            offer_repo_setup: None,
            run_command: Some(&mut run_cmd),
        },
        Some(&mut cloud_hook),
        Cursor::new(replies.as_bytes().to_vec()),
        &mut stdout,
        &mut stderr,
    );

    let out = String::from_utf8_lossy(&stdout);
    let err = String::from_utf8_lossy(&stderr);
    assert_eq!(code, 0, "stderr={err}\nstdout={out}");

    // Step 1 upgraded Node 18 -> 22.18.0, so Step 5 received node_supported=true!
    assert_eq!(staged_node_ok, Some(true), "{out}");
    // Step 3 installed Codex BEFORE Step 4 & Step 5!
    assert_eq!(accounts_seen_providers, vec!["codex"], "{out}");
    assert!(out.contains("✓ Found Codex."), "{out}");

    // Step 5: NEVER created ghost ~/.claude/skills, ~/.claude.json, or ~/.claude/CLAUDE.md!
    assert!(home.join(".agents/skills/pdd/SKILL.md").is_file());
    assert!(home.join(".agents/skills/autopilot/SKILL.md").is_file());
    assert!(!home.join(".claude/skills").exists());
    assert!(!home.join(".claude.json").exists());
    assert!(!home.join(".claude/CLAUDE.md").exists());
    assert!(!home.join(".gemini/GEMINI.md").exists());

    // Step 5: Registered Codex MCP and wrote 0.2.0 Prompt Space block while preserving user text!
    assert!(fs::read_to_string(home.join(".codex/config.toml"))
        .unwrap()
        .contains("[mcp_servers.pdd]"));
    let codex_agents = fs::read_to_string(home.join(".codex/AGENTS.md")).unwrap();
    assert!(codex_agents.contains("# My Personal Codex Rules\nKeep diffs small.\n"));
    assert!(codex_agents.contains(PDD_BLOCK));

    // Step 6: Clean Ready screen tailored to Codex, zero CLI command dump!
    assert!(out.contains("Step 6/6 — Ready!"), "{out}");
    assert!(
        out.contains("`codex` (or `pdd codex` with PDD Cloud accounts)"),
        "{out}"
    );
    assert!(out.contains("Prompt Space first"), "{out}");
    assert!(out.contains("`pdd help`"), "{out}");
    assert!(!out.contains("pdd draw"), "{out}");
    assert!(!out.contains("pdd lint"), "{out}");
    assert!(!out.contains("needed for live previews"), "{out}");
}

#[cfg(unix)]
#[test]
fn step4_skips_accounts_quietly_when_cloud_access_not_active_and_step5_global_prompt_space_is_idempotent(
) {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let cwd = tmp.path().join("work");
    let bin = tmp.path().join("bin");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();
    fs::create_dir_all(&bin).unwrap();
    make_exec(&bin.join("git"), "#!/bin/sh\necho 'git version 2.45.0'\n");
    make_exec(&bin.join("node"), "#!/bin/sh\necho v22.18.0\n");
    make_exec(&bin.join("codex"), "#!/bin/sh\nexit 0\n");

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert("PATH".to_string(), bin.to_string_lossy().into_owned());
    env.insert("GH_TOKEN".to_string(), "gho_pending".to_string());

    let mut pending_hook = |_stdin: &mut Cursor<Vec<u8>>, out: &mut Vec<u8>| {
        use std::io::Write;
        let _ = writeln!(out, "  • Prompt Interpreter access: pending review.");
        CloudAccessStatus::Pending
    };
    let mut accounts_called = false;
    let mut accounts_hook =
        |_active: bool, _providers: &[&str], _stdin: &mut Cursor<Vec<u8>>, _out: &mut Vec<u8>| {
            accounts_called = true;
        };

    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let code = run_setup_with_cloud_status(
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
        SetupHooks {
            setup_accounts: Some(&mut accounts_hook),
            ..Default::default()
        },
        Some(&mut pending_hook),
        Cursor::new(Vec::new()),
        &mut stdout,
        &mut stderr,
    );
    assert_eq!(code, 0);
    assert!(
        !accounts_called,
        "Step 4 must never invoke accounts hook when Prompt Interpreter access is not active"
    );
    let out = String::from_utf8_lossy(&stdout);
    assert!(
        out.contains("PDD Cloud accounts: available once Prompt Interpreter access is active"),
        "{out}"
    );
    assert!(
        out.contains("Setup incomplete — still needed: Prompt Interpreter access (pending review)"),
        "{out}"
    );
    assert!(
        out.contains(
            "Check approval status anytime with `pdd request-access --status`, then re-run `pdd setup` once approved."
        ),
        "{out}"
    );
    assert!(!out.contains("Done!"), "{out}");

    // Global Prompt Space default idempotency + existing content preservation + installed-only scope.
    let first = apply_global_prompt_space_default(&home, &env, &["codex", "gemini"]).unwrap();
    assert_eq!(first.updated_files.len(), 2);
    assert!(home.join(".codex/AGENTS.md").is_file());
    assert!(home.join(".gemini/GEMINI.md").is_file());
    assert!(!home.join(".claude/CLAUDE.md").exists());

    let second = apply_global_prompt_space_default(&home, &env, &["codex", "gemini"]).unwrap();
    assert!(second.updated_files.is_empty());
    assert_eq!(second.unchanged_files.len(), 2);
}
