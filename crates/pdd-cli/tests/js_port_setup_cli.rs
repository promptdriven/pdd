//! Rust ports of the setup-area JS tests that need the real `pdd` binary (session-skills,
//! release-notice, path-diagnostic, setup, setup-defaults, project-setup, cli-ux-polish).
//! Every run uses a temp HOME, a cleared environment and a PATH with only fake tools.

#[path = "../../test-support/cloud_stub.rs"]
mod cloud_stub;
use cloud_stub::EphemeralCloudOkStub;
use pdd_setup::project::PDD_BLOCK;
use pdd_setup::skills::{setup_skills, SetupSkillsOptions};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

#[path = "../../test-support/executable.rs"]
mod test_executable;

const VERSION: &str = env!("CARGO_PKG_VERSION");

fn s(path: &Path) -> String {
    path.to_string_lossy().into_owned()
}

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap()
}

fn make_exec(path: &Path, body: &str) {
    test_executable::write_executable(path, body, 0o755);
}

struct Sandbox {
    _tmp: tempfile::TempDir,
    root: PathBuf,
    home: PathBuf,
    project: PathBuf,
    /// A PATH folder that holds only `git`.
    tools: PathBuf,
    cloud: EphemeralCloudOkStub,
}

fn sandbox() -> Sandbox {
    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let home = root.join("home");
    let project = root.join("project");
    let tools = root.join("tools");
    for dir in [&home, &project, &tools] {
        fs::create_dir_all(dir).unwrap();
    }
    let git = [
        "/usr/bin/git",
        "/bin/git",
        "/opt/homebrew/bin/git",
        "/usr/local/bin/git",
    ]
    .into_iter()
    .find(|p| Path::new(p).is_file())
    .expect("git");
    symlink(git, tools.join("git")).unwrap();
    make_exec(&tools.join("node"), "#!/bin/sh\necho v22.16.0\n");
    Sandbox {
        _tmp: tmp,
        root,
        home,
        project,
        tools,
        cloud: EphemeralCloudOkStub::start(),
    }
}

impl Sandbox {
    /// HOME, PATH, no update check, no PATH diagnosis; `extra` adds or replaces values.
    fn env(&self, extra: &[(&str, &str)]) -> BTreeMap<String, String> {
        let mut env: BTreeMap<String, String> = [
            ("HOME", s(&self.home)),
            ("PATH", s(&self.tools)),
            ("PDD_NO_UPDATE_CHECK", "1".to_string()),
            ("PDD_PATH_DIAG_DONE", "1".to_string()),
            ("PDD_RUNTIME_CLIENT_NO_INSTALL", "1".to_string()),
            ("PDD_ACCOUNTS_URL", self.cloud.origin.clone()),
        ]
        .into_iter()
        .map(|(k, v)| (k.to_string(), v))
        .collect();
        for (k, v) in extra {
            env.insert(k.to_string(), v.to_string());
        }
        env
    }
}

fn pdd(cwd: &Path, env: &BTreeMap<String, String>, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(cwd)
        .env_clear()
        .envs(env)
        .output()
        .unwrap()
}

fn text(out: &Output) -> (Option<i32>, String, String) {
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn git_init(dir: &Path, sb: &Sandbox) {
    let out = pdd_free_git(dir, sb, &["init", "-q"]);
    assert!(out.status.success());
}

fn pdd_free_git(dir: &Path, sb: &Sandbox, args: &[&str]) -> Output {
    Command::new(sb.tools.join("git"))
        .args(args)
        .current_dir(dir)
        .env_clear()
        .env("HOME", &sb.home)
        .output()
        .unwrap()
}

/// A copy of the bundled pdd skill in `folder`, with an older marker or version line.
fn skill_copy(folder: &Path, marker_version: Option<&str>, line_version: Option<&str>) {
    let env = BTreeMap::new();
    setup_skills(&SetupSkillsOptions {
        package_root: None,
        cwd: folder,
        home: folder,
        claude_config_dir: None,
        codex_home: None,
        skills_dir: Some(&s(folder)),
        env: &env,
    })
    .unwrap();
    let dir = folder.join("pdd");
    match marker_version {
        Some(v) => write(
            &dir.join(".pdd-skill.json"),
            &json!({"package": "pdd", "version": v, "digest": "old"}).to_string(),
        ),
        None => fs::remove_file(dir.join(".pdd-skill.json")).unwrap(),
    }
    if let Some(v) = line_version {
        let re = regex::Regex::new(r"(?m)^(\s*pdd-skills:).*$").unwrap();
        let skill = read(&dir.join("SKILL.md"));
        write(
            &dir.join("SKILL.md"),
            &re.replace(&skill, format!("${{1}} {v}")),
        );
    }
}

fn line_for<'a>(stderr: &'a str, prefix: &str) -> Option<&'a str> {
    stderr.lines().find(|l| l.starts_with(prefix))
}

// test/release-notice.test.mjs (--version notice) and test/session-skills.test.mjs
// (INSTALL8/9/10/13/16: --version warns on stderr only, setup repairs user copies).
#[test]
fn version_keeps_stdout_clean_and_warns_about_old_skills_and_new_releases_on_stderr() {
    let sb = sandbox();
    let state = sb.root.join("state");
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_millis() as u64;
    write(
        &state.join("release-check.json"),
        &json!({"checkedAt": now, "latestTag": "v99.0.0", "latestVersion": "99.0.0", "notifiedAt": null}).to_string(),
    );
    let custom_codex = sb.root.join("custom-codex");
    let mut env = sb.env(&[
        ("PDD_STATE_DIR", &s(&state)),
        ("CODEX_HOME", &s(&custom_codex)),
    ]);
    env.remove("PDD_NO_UPDATE_CHECK");

    let agents = sb.home.join(".agents/skills");
    let project_codex = sb.project.join(".codex/skills");
    skill_copy(&agents, Some("0.0.1"), None);
    skill_copy(&project_codex, None, Some("0.1.12"));
    skill_copy(&custom_codex.join("skills"), Some("0.1.16"), None);
    write(
        &agents.join("pdd-bug/SKILL.md"),
        "---\nname: pdd-bug\nmetadata:\n  pdd-skills: 0.1.39\n---\nOld skill.\n",
    );

    let (code, out, err) = text(&pdd(&sb.project, &env, &["--version"]));
    assert_eq!(code, Some(0), "{err}");
    assert_eq!(out, format!("{VERSION}\n"));
    assert!(
        err.contains("99.0.0") && err.contains("pdd update"),
        "{err}"
    );
    let user_cmd = "npx skills add promptdriven/pdd -g -a codex -a claude-code -y";
    let older = format!("are older than pdd {VERSION}");
    let agents_line = line_for(&err, &format!("PDD skills in {} ", agents.display())).expect(&err);
    assert!(
        agents_line.contains(&older) && agents_line.contains("pdd is 0.0.1"),
        "{agents_line}"
    );
    assert!(agents_line.contains(user_cmd) && agents_line.contains("pdd setup"));
    let project_line =
        line_for(&err, &format!("PDD skills in {} ", project_codex.display())).expect(&err);
    assert!(project_line.contains("pdd is 0.1.12"), "{project_line}");
    assert!(project_line.contains(&user_cmd.replace(" -g", "")) && !project_line.contains(" -g "));
    let custom_line = line_for(
        &err,
        &format!("PDD skills in {} ", custom_codex.join("skills").display()),
    )
    .expect(&err);
    assert!(
        custom_line.contains("pdd is 0.1.16") && custom_line.contains(" -g "),
        "{custom_line}"
    );
    let retired = line_for(
        &err,
        &format!("Retired PDD skills remain in {}", agents.display()),
    )
    .expect(&err);
    assert!(
        retired.contains("pdd-bug (0.1.39)") && retired.contains("Run: pdd setup"),
        "{retired}"
    );
    assert!(
        read(&agents.join("pdd/.pdd-skill.json")).contains("0.0.1"),
        "--version changes nothing"
    );

    // `pdd setup` repairs the pdd-owned user copy and removes the retired one.
    let mut setup_env = env.clone();
    setup_env.insert("PDD_NO_UPDATE_CHECK".into(), "1".into());
    let (code, out, err) = text(&pdd(&sb.project, &setup_env, &["setup"]));
    assert_eq!(code, Some(0), "{err}");
    assert!(
        out.contains("Updated 1 PDD skill in ~/.agents/skills: pdd"),
        "{out}"
    );
    assert!(
        out.contains("Removed retired PDD skills from ~/.agents/skills: pdd-bug"),
        "{out}"
    );
    let (_, out, err) = text(&pdd(&sb.project, &env, &["--version"]));
    assert_eq!(out, format!("{VERSION}\n"));
    assert!(
        line_for(&err, &format!("PDD skills in {} ", agents.display())).is_none(),
        "{err}"
    );
    assert!(!err.contains("Retired PDD skills"), "{err}");
    assert!(line_for(&err, &format!("PDD skills in {} ", project_codex.display())).is_some());
}

// test/path-diagnostic.test.mjs PATH8/PATH9: `pdd --version` names an unscoped npm "pdd" package.
#[test]
fn version_flags_an_unscoped_npm_pdd_package_on_path() {
    for legacy in [false, true] {
        let sb = sandbox();
        let prefix = sb.root.join("npm-global");
        let pkg = prefix.join("lib/node_modules/pdd");
        fs::create_dir_all(prefix.join("bin")).unwrap();
        if legacy {
            make_exec(&pkg.join("bin/pdd.mjs"), "#!/bin/sh\nprintf '0.1.31\\n'\n");
            write(
                &pkg.join("package.json"),
                r#"{"name":"pdd","version":"0.1.31","bin":{"pdd":"bin/pdd.mjs"}}"#,
            );
            symlink(
                "../lib/node_modules/pdd/bin/pdd.mjs",
                prefix.join("bin/pdd"),
            )
            .unwrap();
        } else {
            write(
                &pkg.join("package.json"),
                r#"{"name":"pdd","version":"0.4.14","description":"PDD Framework"}"#,
            );
        }
        let path = format!("{}:{}", s(&prefix.join("bin")), s(&sb.tools));
        let mut env = sb.env(&[("PATH", &path)]);
        env.remove("PDD_PATH_DIAG_DONE");
        let (code, out, err) = text(&pdd(&sb.project, &env, &["--version"]));
        assert_eq!(code, Some(0), "{err}");
        assert_eq!(out, format!("{VERSION}\n"));
        assert_eq!(
            err, "",
            "piped/non-TTY --version must stay clean on stderr: {err}"
        );
        let version_diag = pdd_setup::install::path_diag::path_diagnostic(
            None,
            Some(Path::new(env!("CARGO_BIN_EXE_pdd"))),
            &sb.project,
            &env,
            "version",
        );
        assert_eq!(
            version_diag.len(),
            1,
            "expected concise 1-line hint in version mode: {version_diag:?}"
        );
        assert!(
            version_diag[0].contains("pdd doctor"),
            "expected pdd doctor hint: {version_diag:?}"
        );
        let setup_diag = pdd_setup::install::path_diag::path_diagnostic(
            None,
            Some(Path::new(env!("CARGO_BIN_EXE_pdd"))),
            &sb.project,
            &env,
            "setup",
        )
        .join("\n");
        let found = if legacy {
            "Found unscoped npm package \"pdd\""
        } else {
            "Found the unrelated npm package \"pdd\""
        };
        assert!(setup_diag.contains(found), "{setup_diag}");
        assert!(
            setup_diag.contains("npm uninstall -g pdd && npm install -g @promptdriven/pdd"),
            "{setup_diag}"
        );
        assert!(!setup_diag.contains("--force"));
    }
}

// test/session-skills.test.mjs INSTALL2/5/6, test/cli-ux-polish.test.mjs (gh state, closing line)
// and test/setup-defaults.test.mjs (--update output).
#[test]
fn setup_installs_each_agent_folder_once_and_reports_the_gh_state() {
    let sb = sandbox();
    let env = sb.env(&[]);
    let (code, out, err) = text(&pdd(&sb.project, &env, &["setup"]));
    assert_eq!(code, Some(0), "{err}");
    assert!(
        out.contains("Installed 2 PDD skills to ~/.agents/skills: pdd, autopilot\n"),
        "{out}"
    );
    assert!(
        !sb.home.join(".claude/skills").exists() && !sb.home.join(".claude.json").exists(),
        "must never create ghost ~/.claude/skills or ~/.claude.json when Claude Code is not installed"
    );
    assert!(
        out.contains("not installed") && out.contains("gh auth login"),
        "{out}"
    );
    assert!(
        out.contains("Step 6/6 — Next")
            && out.contains("Sign in to GitHub: gh auth login")
            && out.trim_end().ends_with(" left.")
            && !out.contains("needed for live previews")
            && !out.contains("Done!"),
        "{out}"
    );
    assert!(
        !sb.home.join(".gemini").exists(),
        "no Antigravity on a clean machine"
    );
    assert_eq!(
        fs::read_dir(&sb.project).unwrap().count(),
        0,
        "setup never writes repo files"
    );
    let skill = sb.home.join(".agents/skills/pdd/SKILL.md");
    let before = fs::metadata(&skill).unwrap().modified().unwrap();

    let (code, out, _) = text(&pdd(&sb.project, &env, &["setup"]));
    assert_eq!(code, Some(0));
    assert!(
        out.contains("PDD skills found in ~/.agents/skills\n"),
        "{out}"
    );
    assert!(
        !out.contains("Installed") && !out.contains("Updated"),
        "{out}"
    );
    assert_eq!(fs::metadata(&skill).unwrap().modified().unwrap(), before);

    // gh on PATH but signed out, and a token in the environment.
    make_exec(&sb.tools.join("gh"), "#!/bin/sh\nexit 1\n");
    let (_, out, _) = text(&pdd(&sb.project, &env, &["setup"]));
    assert!(
        out.contains("GitHub CLI (gh) is not signed in")
            && !out.contains("GitHub CLI (gh) is not installed"),
        "{out}"
    );
    let (_, out, _) = text(&pdd(
        &sb.project,
        &sb.env(&[("GH_TOKEN", "gho_demo")]),
        &["setup"],
    ));
    assert!(out.contains("sign-in detected"), "{out}");

    // --update: no gh line, no closing line, no new MCP registration.
    fs::create_dir_all(sb.home.join(".codex")).unwrap();
    let (code, out, err) = text(&pdd(&sb.project, &env, &["setup", "--update"]));
    assert_eq!(code, Some(0), "{err}");
    assert!(
        !out.contains("GitHub CLI") && !out.contains("Done!") && !out.contains("No config change"),
        "{out}"
    );
    assert!(!sb.home.join(".codex/config.toml").exists());

    // CLAUDE_CONFIG_DIR moves the Claude skills; nothing else lands in HOME.
    let sb2 = sandbox();
    let config = sb2.root.join("claude config");
    let (code, out, err) = text(&pdd(
        &sb2.project,
        &sb2.env(&[("CLAUDE_CONFIG_DIR", &s(&config))]),
        &["setup"],
    ));
    assert_eq!(code, Some(0), "{err}");
    assert!(
        out.contains(&format!(
            "Installed 2 PDD skills to {}: pdd, autopilot\n",
            config.join("skills").display()
        )),
        "{out}"
    );
    let in_home: Vec<String> = fs::read_dir(&sb2.home)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(in_home, [".agents"]);

    // One broken agent folder fails setup, and the other detected agent still installs.
    let sb3 = sandbox();
    write(&sb3.home.join(".agents"), "not a folder\n");
    write(&sb3.home.join(".claude.json"), "{}\n");
    let (code, _, err) = text(&pdd(&sb3.project, &sb3.env(&[]), &["setup"]));
    assert_eq!(code, Some(1));
    assert!(
        err.contains("pdd setup: the PDD skills could not be installed in")
            && err.contains(".agents/skills"),
        "{err}"
    );
    assert!(sb3.home.join(".claude/skills/pdd/SKILL.md").is_file());
}

#[test]
fn setup_agent_option_rejects_unknown_agents_before_any_step() {
    let sb = sandbox();
    let env = sb.env(&[]);
    for args in [
        &["setup", "--agent", "vim"][..],
        &["setup", "--yes", "--agent", "codex,vim"],
    ] {
        let (code, out, err) = text(&pdd(&sb.project, &env, args));
        assert_eq!(code, Some(2), "{args:?}: {out}{err}");
        assert!(out.is_empty(), "{args:?}: {out}");
        assert!(
            err.contains("unknown agent `vim`") && err.contains("codex, claude, or agy"),
            "{err}"
        );
    }
    assert!(!sb.home.join(".agents").exists());

    // Known agents pass; without npm, setup lists the install instead of guessing.
    let (code, out, err) = text(&pdd(
        &sb.project,
        &sb.env(&[("PDD_SETUP_NO_INSTALL", "1")]),
        &["setup", "--yes", "--agent", "codex", "--agent", "claude"],
    ));
    assert_eq!(code, Some(0), "{err}");
    assert!(
        out.contains(". Install Codex (needs npm): pdd setup --yes --agent codex\n")
            && out.contains(". Install Claude Code (needs npm): pdd setup --yes --agent claude\n"),
        "{out}"
    );
}

// test/setup-defaults.test.mjs and test/setup.test.mjs SETUP3/SETUP5.
#[test]
fn setup_options_and_mcp_config_problems_set_the_exit_code() {
    let sb = sandbox();
    let env = sb.env(&[]);
    for args in [
        &["setup", "--yes", "--yes"][..],
        &["setup", "--yes=true"],
        &["setup", "--update", "--update"],
        &["setup", "--update=true"],
        &["setup", "--skills-dir"],
        &["setup", "extra"],
        &["init", "extra"],
    ] {
        let (code, _, err) = text(&pdd(&sb.project, &env, args));
        assert_eq!(code, Some(2), "{args:?}");
        assert!(!err.trim().is_empty(), "{args:?}");
    }
    assert!(
        !sb.home.join(".agents").exists(),
        "a rejected command changes nothing"
    );

    // --yes registers the detected agent without asking and never touches the repo.
    git_init(&sb.project, &sb);
    fs::create_dir_all(sb.home.join(".codex")).unwrap();
    let (code, out, err) = text(&pdd(&sb.project, &env, &["setup", "--yes"]));
    assert_eq!(code, Some(0), "{err}");
    assert!(read(&sb.home.join(".codex/config.toml")).contains("[mcp_servers.pdd]"));
    assert!(!out.contains("[y/N"), "{out}");
    let repo: Vec<String> = fs::read_dir(&sb.project)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(repo, [".git"]);
    assert!(!sb.home.join(".gemini/config").exists());

    // Antigravity, when present, gets skills and MCP tools too; --skills-dir picks a folder.
    fs::create_dir_all(sb.home.join(".gemini/antigravity-cli")).unwrap();
    assert_eq!(
        pdd(&sb.project, &env, &["setup", "--yes"]).status.code(),
        Some(0)
    );
    assert!(sb.home.join(".gemini/skills/pdd/SKILL.md").is_file());
    assert!(sb.home.join(".gemini/config/skills/pdd/SKILL.md").is_file());
    assert!(sb.home.join(".gemini/config/mcp_config.json").is_file());
    let custom = sb.root.join("my-skills");
    assert_eq!(
        pdd(&sb.project, &env, &["setup", "--skills-dir", &s(&custom)])
            .status
            .code(),
        Some(0)
    );
    assert!(custom.join("pdd/SKILL.md").is_file());

    // A symlinked MCP config warns and exits 0; a malformed one exits 1.
    let sym = sandbox();
    let target = sym.home.join("target.toml");
    write(&target, "model = \"keep\"\n");
    fs::create_dir_all(sym.home.join(".codex")).unwrap();
    symlink(&target, sym.home.join(".codex/config.toml")).unwrap();
    let (code, _, err) = text(&pdd(&sym.project, &sym.env(&[]), &["setup", "--yes"]));
    assert_eq!(code, Some(0), "{err}");
    assert!(
        err.contains("warning:")
            && err.contains("symlink")
            && err.contains("register PDD manually"),
        "{err}"
    );
    assert_eq!(read(&target), "model = \"keep\"\n");
    let bad = sandbox();
    write(&bad.home.join(".codex/config.toml"), "[broken");
    let (code, _, err) = text(&pdd(&bad.project, &bad.env(&[]), &["setup", "--yes"]));
    assert_eq!(code, Some(1));
    assert!(err.contains("malformed TOML"), "{err}");
}

// test/setup.test.mjs SETUP1-3, test/project-setup.test.mjs and test/cli-ux-polish.test.mjs (init).
#[test]
fn init_writes_the_block_in_place_and_refuses_unsafe_files() {
    let sb = sandbox();
    let env = sb.env(&[]);
    let dir = &sb.project;
    let crlf_block = PDD_BLOCK.replace('\n', "\r\n");
    write(&dir.join("AGENTS.md"), "# Agents\n");
    write(
        &dir.join("CLAUDE.md"),
        "# Team rules\r\n\r\nUse tabs.\r\n\r\n<!-- pdd:start -->\r\nold PDD text\r\n<!-- pdd:end -->\r\n\r\n## More\r\nKeep me.\r\n",
    );
    write(
        &dir.join("package.json"),
        r#"{"name":"demo","scripts":{"test":"node --test"}}"#,
    );
    let (code, out, err) = text(&pdd(dir, &env, &["init"]));
    assert_eq!(code, Some(0), "{err}");
    assert!(
        out.contains("AGENTS.md, CLAUDE.md") && !out.contains(&s(dir)),
        "{out}"
    );
    assert!(out.contains("not a Git repository"), "{out}");
    assert!(
        out.contains("javascript") && out.contains("npm test"),
        "{out}"
    );
    assert_eq!(
        read(&dir.join("AGENTS.md")),
        format!("# Agents\n\n{PDD_BLOCK}\n")
    );
    assert_eq!(
        read(&dir.join("CLAUDE.md")),
        format!("# Team rules\r\n\r\nUse tabs.\r\n\r\n{crlf_block}\r\n\r\n## More\r\nKeep me.\r\n")
    );
    let (code, out, _) = text(&pdd(dir, &env, &["init"]));
    assert_eq!(code, Some(0));
    assert!(out.to_lowercase().contains("no change"), "{out}");
    write(&dir.join("AGENTS.md"), "# Agents\nNo trailing newline");
    fs::remove_file(dir.join("CLAUDE.md")).unwrap();
    assert_eq!(pdd(dir, &env, &["init"]).status.code(), Some(0));
    assert_eq!(
        read(&dir.join("AGENTS.md")),
        format!("# Agents\nNo trailing newline\n\n{PDD_BLOCK}\n")
    );

    // An unmatched marker or a symlink out of the repo is refused without a write.
    let broken = "# Rules\n<!-- pdd:start -->\nno end marker\n";
    write(&dir.join("AGENTS.md"), broken);
    let (code, out, err) = text(&pdd(dir, &env, &["init"]));
    assert_eq!(code, Some(1));
    assert!(
        !out.contains("PDD block") && err.contains("pdd:start"),
        "{out}{err}"
    );
    assert_eq!(read(&dir.join("AGENTS.md")), broken);
    fs::remove_file(dir.join("AGENTS.md")).unwrap();
    let outside = sb.root.join("real-claude.md");
    write(&outside, "# Original\n");
    symlink(&outside, dir.join("CLAUDE.md")).unwrap();
    let (code, _, err) = text(&pdd(dir, &env, &["init"]));
    assert_eq!(code, Some(1));
    assert!(err.contains("symbolic link"), "{err}");
    assert_eq!(read(&outside), "# Original\n");

    // In a Git repo, CLAUDE.md -> AGENTS.md gets one block and status sees it.
    let repo = sb.root.join("repo");
    fs::create_dir_all(&repo).unwrap();
    git_init(&repo, &sb);
    write(&repo.join("AGENTS.md"), "# Repo Rules\n");
    symlink("AGENTS.md", repo.join("CLAUDE.md")).unwrap();
    let (code, out, err) = text(&pdd(&repo, &env, &["init"]));
    assert_eq!(code, Some(0), "{err}");
    assert!(!out.contains("not a Git repository"), "{out}");
    assert!(fs::symlink_metadata(repo.join("CLAUDE.md"))
        .unwrap()
        .file_type()
        .is_symlink());
    assert_eq!(
        read(&repo.join("AGENTS.md"))
            .matches("<!-- pdd:start -->")
            .count(),
        1
    );
    let (code, out, _) = text(&pdd(&repo, &env, &["status", "--json"]));
    assert_eq!(code, Some(0));
    let status: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(status["has_pdd_block"], true);
    assert_eq!(status["instruction_file"], "CLAUDE.md");

    // CLAUDE.md is created only when Claude Code is installed, not for a bare ~/.claude/skills.
    for (marker, want_claude) in [
        (".claude/skills/pdd/SKILL.md", false),
        (".claude.json", true),
    ] {
        let other = sandbox();
        write(&other.home.join(marker), "{}\n");
        assert_eq!(
            pdd(&other.project, &other.env(&[]), &["init"])
                .status
                .code(),
            Some(0)
        );
        assert_eq!(
            read(&other.project.join("AGENTS.md")),
            format!("{PDD_BLOCK}\n")
        );
        assert_eq!(
            other.project.join("CLAUDE.md").exists(),
            want_claude,
            "{marker}"
        );
    }
}

// test/project-setup.test.mjs: `pdd status --files` lists up to 20 paths and groups the rest.
#[test]
fn status_files_groups_by_folder_above_twenty_paths() {
    let sb = sandbox();
    let env = sb.env(&[]);
    let repo = &sb.project;
    git_init(repo, &sb);
    write(&repo.join("prompts/app.prompt.md"), "# App\n");
    let (code, out, err) = text(&pdd(repo, &env, &["status"]));
    assert_eq!(code, Some(0), "{err}");
    assert!(out.contains("Repo init: optional (run pdd init"), "{out}");
    assert!(!out.contains("Verify paths"), "{out}");
    let (_, out, _) = text(&pdd(repo, &env, &["status", "--files"]));
    assert!(
        out.contains("Prompts (1):\n  prompts/app.prompt.md\n"),
        "{out}"
    );

    for i in 0..25 {
        write(
            &repo.join(format!("prompts/cli/cmd-{i:02}.prompt.md")),
            "# Cmd\n",
        );
    }
    let (code, out, err) = text(&pdd(repo, &env, &["status", "--files"]));
    assert_eq!(code, Some(0), "{err}");
    for want in [
        "Prompts (26):",
        "  prompts/ (1)",
        "  prompts/cli/ (25)",
        "(run pdd status --files --all or --json for all 26 paths)",
    ] {
        assert!(out.contains(want), "{want}: {out}");
    }
    assert!(!out.contains("cmd-00.prompt.md"));
    let (_, out, _) = text(&pdd(repo, &env, &["status", "--files", "--all"]));
    assert!(
        out.contains("  prompts/cli/cmd-00.prompt.md")
            && out.contains("  prompts/cli/cmd-24.prompt.md")
    );
    assert!(!out.contains("for all 26 paths"));

    for args in [
        &["status", "--files", "--changed"][..],
        &["status", "--files", "--check"],
        &["status", "--files", "prompts/app.prompt.md"],
        &["status", "--all"],
    ] {
        let (code, _, err) = text(&pdd(repo, &env, args));
        assert_eq!(code, Some(2), "{args:?}");
        assert!(!err.trim().is_empty(), "{args:?}");
    }
}

// test/session-skills.test.mjs INSTALL1 and test/path-diagnostic.test.mjs PATH1/PATH3:
// read-only commands write nothing, and `--version` names a pdd that PATH picks first.
#[test]
fn read_only_commands_write_nothing_and_version_names_a_shadowing_pdd() {
    let sb = sandbox();
    let config = sb.root.join("claude config");
    let mut env = sb.env(&[("CLAUDE_CONFIG_DIR", &s(&config))]);
    env.remove("PDD_PATH_DIAG_DONE");
    for args in [
        &["--version"][..],
        &["--help"],
        &["help", "prompting"],
        &["completion", "bash"],
    ] {
        let (code, _, err) = text(&pdd(&sb.project, &env, args));
        assert_eq!(code, Some(0), "{args:?}: {err}");
        assert_eq!(err, "", "{args:?}");
    }
    let legacy = sb.root.join("legacy-bin");
    make_exec(
        &legacy.join("pdd"),
        "#!/bin/sh\necho 'pdd, version 0.0.305'\n",
    );
    env.insert("PATH".into(), format!("{}:{}", s(&legacy), s(&sb.tools)));
    let (code, out, err) = text(&pdd(&sb.project, &env, &["--version"]));
    assert_eq!(code, Some(0));
    assert_eq!(out, format!("{VERSION}\n"));
    assert_eq!(
        err, "",
        "piped/non-TTY --version must stay clean on stderr: {err}"
    );
    let diag = pdd_setup::install::path_diag::path_diagnostic(
        None,
        Some(Path::new(env!("CARGO_BIN_EXE_pdd"))),
        &sb.project,
        &env,
        "version",
    );
    assert_eq!(diag.len(), 1, "expected 1-line version PATH hint: {diag:?}");
    assert!(
        diag[0].contains("PATH selects:")
            && diag[0].contains("pdd, version 0.0.305")
            && diag[0].contains("pdd doctor"),
        "{diag:?}"
    );
    assert_eq!(fs::read_dir(&sb.home).unwrap().count(), 0);
    assert_eq!(fs::read_dir(&sb.project).unwrap().count(), 0);
    assert!(!config.exists());
}

fn setup_with_terminal(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    reply: &str,
    changed_file: &str,
    args: &[&str],
) -> Output {
    // Resolve the test driver using the test runner's PATH; the CLI itself sees
    // only the sandbox PATH and home, just like the other subprocess tests.
    let driver_path = std::env::var_os("PATH").unwrap();
    let python = std::env::split_paths(&driver_path)
        .map(|dir| dir.join("python3"))
        .find(|path| path.is_file())
        .expect("python3 is required for the setup PTY tests");
    Command::new(python)
        .args([
            "-c",
            include_str!("parity/setup_pty.py"),
            env!("CARGO_BIN_EXE_pdd"),
            reply,
            changed_file,
        ])
        .args(args)
        .current_dir(cwd)
        .env_clear()
        .envs(env)
        .output()
        .expect("python3 is required for the setup PTY tests")
}

#[test]
fn setup_terminal_consent_covers_only_the_previewed_worktree_changes() {
    for (reply, flags, should_write) in [
        ("", &[][..], true),
        ("y", &[][..], true),
        ("  YeS  ", &["--yes"][..], true),
        ("n", &["--yes"][..], false),
        ("EOF", &["--yes"][..], false),
        ("later", &[][..], false),
    ] {
        let sb = sandbox();
        git_init(&sb.project, &sb);
        let nested = sb.project.join("docs");
        fs::create_dir(&nested).unwrap();
        let agents = sb.project.join("AGENTS.md");
        let claude = sb.project.join("CLAUDE.md");
        write(&claude, "# Claude\r\n");
        let args = [&["setup"][..], flags].concat();
        let (code, out, err) = text(&setup_with_terminal(
            &nested,
            &sb.env(&[]),
            reply,
            "",
            &args,
        ));
        assert_eq!(code, Some(0), "{out}{err}");
        assert!(
            out.contains(&format!("Repository setup in {}:", s(&sb.project))),
            "{out}"
        );
        assert!(
            out.contains(
                "  Create AGENTS.md\r\n  Update CLAUDE.md\r\nApply repository setup? [Y/n]"
            ),
            "{out}"
        );
        if should_write {
            let instructions = read(&agents);
            for text in [
                "Prompt Space",
                "Story cases",
                "pdd lint --fix",
                "pdd test --no-open",
                "Passing Stories finish Prompt Space when headless",
                "pdd <PROMPT.md|STORY>",
                "write zero implementation code until the user asks to move to Code Space",
                "If a check fails, fix the prompt or test and re-run.",
                "If checks still fail or cannot run, stop and report the blocker",
                "unless the person explicitly opts out",
                "pdd request-access --status",
                "Code Space",
                "repo checks",
                "$pdd",
                "/pdd",
            ] {
                assert!(instructions.contains(text), "{instructions}");
            }
            assert_eq!(instructions.lines().count(), 6);
            assert!(read(&claude).contains("\r\n"));
            let (code, second, err) = text(&setup_with_terminal(
                &nested,
                &sb.env(&[]),
                "EOF",
                "",
                &["setup", "--yes"],
            ));
            assert_eq!(code, Some(0), "{second}{err}");
            assert!(!second.contains("Apply repository setup?"), "{second}");
        } else {
            assert!(!agents.exists(), "reply {reply:?} did not consent");
            assert_eq!(read(&claude), "# Claude\r\n");
        }
        assert!(!nested.join("AGENTS.md").exists());
    }
}

#[test]
fn setup_skips_repository_offer_with_guards_even_when_yes_is_set() {
    for (terminal, git, ci, flag) in [
        (false, true, "", ""),
        (true, true, "true", ""),
        (true, true, "1", ""),
        (true, true, "false", ""),
        (true, true, "", "--update"),
        (true, true, "", "--skip-repo"),
        (true, false, "", ""),
        (false, false, "", "--skip-repo"),
    ] {
        let sb = sandbox();
        if git {
            git_init(&sb.project, &sb);
        }
        let agents = sb.project.join("AGENTS.md");
        write(&agents, "# Keep these instructions\r\n");
        let entries = || {
            let mut names: Vec<_> = fs::read_dir(&sb.project)
                .unwrap()
                .map(|entry| entry.unwrap().file_name())
                .collect();
            names.sort();
            names
        };
        let before = entries();
        let env = sb.env(&[("CI", ci)]);
        let mut args = vec!["setup", "--yes"];
        if !flag.is_empty() {
            args.push(flag);
        }
        let output = if terminal {
            setup_with_terminal(&sb.project, &env, "", "", &args)
        } else {
            let mut child = Command::new(env!("CARGO_BIN_EXE_pdd"))
                .args(&args)
                .current_dir(&sb.project)
                .env_clear()
                .envs(&env)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            child.stdin.take().unwrap().write_all(b"yes\n").unwrap();
            child.wait_with_output().unwrap()
        };
        let (code, out, err) = text(&output);
        assert_eq!(code, Some(0), "{out}{err}");
        assert_eq!(entries(), before);
        assert_eq!(read(&agents), "# Keep these instructions\r\n", "{out}");
        assert!(!out.contains("Apply repository setup?"), "{out}");
        assert!(sb.home.join(".agents/skills/pdd/SKILL.md").is_file());
    }
}

#[test]
fn setup_refuses_invalid_or_changed_preview_and_keeps_machine_setup() {
    let sb = sandbox();
    git_init(&sb.project, &sb);
    let env = sb.env(&[]);
    let agents = sb.project.join("AGENTS.md");
    let claude = sb.project.join("CLAUDE.md");
    write(&agents, "# Agents\n");
    write(&claude, "<!-- pdd:end -->\n");
    let args = ["setup", "--yes"];
    let (code, out, err) = text(&setup_with_terminal(&sb.project, &env, "", "", &args));
    let transcript = format!("{out}{err}");
    assert_eq!(code, Some(1), "{transcript}");
    assert!(
        !transcript.contains("Apply repository setup?"),
        "{transcript}"
    );
    assert!(transcript.contains("CLAUDE.md"), "{transcript}");
    assert!(transcript.contains("Rerun: pdd init"), "{transcript}");
    assert_eq!(read(&agents), "# Agents\n");
    assert!(sb.home.join(".agents/skills/pdd/SKILL.md").is_file());

    fs::remove_file(&claude).unwrap();
    let (code, out, err) = text(&setup_with_terminal(
        &sb.project,
        &env,
        "",
        &s(&agents),
        &args,
    ));
    let transcript = format!("{out}{err}");
    assert_eq!(code, Some(1), "{transcript}");
    assert!(
        transcript.contains("changed after the preview"),
        "{transcript}"
    );
    assert_eq!(read(&agents), "Edited during preview\n");
    assert!(!claude.exists());
}

#[test]
fn setup_six_step_wizard_request_access_and_uninstall_e2e() {
    let sb = sandbox();
    fs::create_dir_all(sb.home.join(".codex")).unwrap();
    write(&sb.home.join(".codex/config.toml"), "model = \"o3\"\n");
    write(&sb.home.join(".local/state/pdd/lease.json"), "{}\n");
    write(
        &sb.home.join(
            ".pdd/runtime-client/current/node_modules/@promptdriven/runtime-client/package.json",
        ),
        "{\"name\":\"@promptdriven/runtime-client\",\"version\":\"2.4.0\"}\n",
    );
    write(&sb.home.join(".claude/history.jsonl"), "{\"keep\":true}\n");

    let env = sb.env(&[("PDD_RUNTIME_CLIENT_NO_INSTALL", "1")]);

    // 1. 6-step setup wizard runs cleanly, reports Setup incomplete when gh/agents are missing,
    //    omits the old CLI command dump, and never creates ghost ~/.claude.json or ~/.claude/skills.
    let (code, out, err) = text(&pdd(&sb.project, &env, &["setup", "--yes"]));
    assert_eq!(code, Some(0), "{err}");
    for needle in [
        "Step 1/6 — Prerequisites",
        "Step 2/6 — Prompt Interpreter access",
        "Step 3/6 — Coding agents",
        "Step 4/6 — PDD Cloud accounts",
        "PDD Cloud accounts: available once Prompt Interpreter access is active",
        "Step 5/6 — Skills, MCP & Prompt Space default",
        "Step 6/6 — Next",
        "Steps left, in order:",
        "Sign in to GitHub: gh auth login",
        "Request Prompt Interpreter access\n       Show the person the Terms of Service at https://promptdriven.ai/terms-of-service and ask them to agree.\n       Only after they say yes, run: pdd request-access --accept-terms --use-case personal\n",
        "`pdd doctor` checks local setup anytime.",
    ] {
        assert!(out.contains(needle), "missing {needle:?} in:\n{out}");
    }
    for forbidden in [
        "needed for live previews",
        "Two ways to work with PDD",
        "pdd draw",
        "pdd lint",
        "pdd test",
        "Done!",
    ] {
        assert!(
            !out.contains(forbidden),
            "unexpected {forbidden:?} in:\n{out}"
        );
    }
    assert!(sb.home.join(".agents/skills/pdd/SKILL.md").is_file());
    assert!(sb.home.join(".agents/skills/autopilot/SKILL.md").is_file());
    assert!(!sb.home.join(".claude/skills").exists());
    assert!(!sb.home.join(".claude.json").exists());
    assert!(read(&sb.home.join(".codex/config.toml")).contains("[mcp_servers.pdd]"));

    // Seed a legacy auto-switch shell block after setup so we can prove non-allowlisted commands
    // (`request-access`, `uninstall --dry-run`) NEVER silently rewrite `~/.zshrc`.
    let zshrc_with_legacy = "export PATH=\"$HOME/bin:$PATH\"\n\n# >>> pdd accounts auto >>>\ncodex() { pdd-codex \"$@\"; }\n# <<< pdd accounts auto <<<\n";
    write(&sb.home.join(".zshrc"), zshrc_with_legacy);

    // 2. request-access rejects conflicting or non-interactive missing-consent args cleanly (exit 2)
    //    WITHOUT silently mutating ~/.zshrc.
    let (code, _, err) = text(&pdd(&sb.project, &env, &["request-access"]));
    assert_eq!(code, Some(2), "{err}");
    assert_eq!(read(&sb.home.join(".zshrc")), zshrc_with_legacy);
    let (code, _, err) = text(&pdd(
        &sb.project,
        &env,
        &["request-access", "--status", "--wait"],
    ));
    assert_eq!(code, Some(2), "{err}");
    assert_eq!(read(&sb.home.join(".zshrc")), zshrc_with_legacy);

    // 3. uninstall --dry-run previews without modifying anything (including ~/.zshrc!).
    let (code, out, err) = text(&pdd(&sb.project, &env, &["uninstall", "--dry-run"]));
    assert_eq!(code, Some(0), "{err}");
    assert!(out.contains("Dry run: no files were changed"), "{out}");
    assert!(out.contains("Legacy shell block:"), "{out}");
    assert_eq!(read(&sb.home.join(".zshrc")), zshrc_with_legacy);
    assert!(sb.home.join(".agents/skills/pdd/SKILL.md").is_file());
    assert!(sb.home.join(".local/state/pdd/lease.json").is_file());

    // 4. uninstall without --yes fails safely in non-interactive mode (exit 2) without changing files.
    let (code, _, err) = text(&pdd(&sb.project, &env, &["uninstall"]));
    assert_eq!(code, Some(2), "{err}");
    assert!(sb.home.join(".agents/skills/pdd/SKILL.md").is_file());

    // 5. uninstall --yes cleanly removes skills, MCP entry, runtime-client cache, state dir, and shell block.
    let (code, out, err) = text(&pdd(&sb.project, &env, &["uninstall", "--yes"]));
    assert_eq!(code, Some(0), "{err}");
    assert!(out.contains("Removed:"), "{out}");
    assert!(out.contains("npm uninstall -g @promptdriven/pdd"), "{out}");
    assert!(!sb.home.join(".agents/skills/pdd").exists());
    assert!(!sb.home.join(".claude/skills/pdd").exists());
    assert!(!sb.home.join(".pdd/runtime-client").exists());
    assert!(!sb.home.join(".local/state/pdd").exists());
    assert!(!read(&sb.home.join(".codex/config.toml")).contains("[mcp_servers.pdd]"));
    assert!(read(&sb.home.join(".codex/config.toml")).contains("model = \"o3\""));
    assert!(!read(&sb.home.join(".zshrc")).contains("pdd accounts auto"));
    assert!(read(&sb.home.join(".zshrc")).contains("export PATH"));
    assert_eq!(
        read(&sb.home.join(".claude/history.jsonl")),
        "{\"keep\":true}\n"
    );

    // 6. Second uninstall run on an already-clean machine exits 0 cleanly even WITHOUT --yes!
    let (code, out, err) = text(&pdd(&sb.project, &env, &["uninstall"]));
    assert_eq!(code, Some(0), "{err}");
    assert!(out.contains("Nothing left to remove"), "{out}");
    let (code, out, err) = text(&pdd(&sb.project, &env, &["uninstall", "--yes"]));
    assert_eq!(code, Some(0), "{err}");
    assert!(out.contains("Nothing left to remove"), "{out}");
}

#[test]
fn p0_3_derive_package_root_resolves_platform_package_and_handoff_runs_on_common_commands() {
    // 1. Both hoisted and nested @promptdriven/pdd-<platform>/bin/pdd resolve to @promptdriven/pdd
    //    even when PDD_PACKAGE_ROOT is absent (un-updated 0.1.68 MCP configs).
    for hoisted in [true, false] {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let main_pkg = root.join("lib/node_modules/@promptdriven/pdd");
        let plat_pkg = if hoisted {
            root.join("lib/node_modules/@promptdriven/pdd-linux-arm64")
        } else {
            main_pkg.join("node_modules/@promptdriven/pdd-linux-arm64")
        };
        write(
            &main_pkg.join("package.json"),
            r#"{"name":"@promptdriven/pdd","version":"0.2.0"}"#,
        );
        write(
            &plat_pkg.join("package.json"),
            r#"{"name":"@promptdriven/pdd-linux-arm64","version":"0.2.0"}"#,
        );
        let plat_bin = plat_pkg.join("bin/pdd");
        make_exec(&plat_bin, "#!/bin/sh\nexit 0\n");

        let empty_env = BTreeMap::new();
        let derived = pdd_cli::derive_package_root(&empty_env, Some(&plat_bin));
        assert_eq!(
            derived.as_deref(),
            Some(main_pkg.as_path()),
            "hoisted={hoisted}"
        );
    }

    // 2. When a legacy 0.1.68 -> current handoff fingerprint exists (pdd-autopilot stamped
    //    with current VERSION and autopilot missing), `pdd doctor` stays strictly read-only,
    //    while common commands like `pdd autopilot` immediately complete the handoff.
    let sb = sandbox();
    let agents_skills = sb.home.join(".agents/skills");
    write(
        &agents_skills.join("pdd-autopilot/SKILL.md"),
        &format!("---\nname: pdd-autopilot\nmetadata:\n  pdd-skills: {VERSION}\n---\nLegacy.\n"),
    );
    write(
        &agents_skills.join("pdd-autopilot/.pdd-skill.json"),
        &json!({"package": "pdd", "version": VERSION, "digest": "legacy"}).to_string(),
    );
    let env = sb.env(&[]);

    // `pdd doctor` must stay strictly read-only and NOT mutate skills on disk.
    let _doc = pdd(&sb.project, &env, &["doctor", "--json"]);
    assert!(
        agents_skills.join("pdd-autopilot").is_dir(),
        "doctor must stay strictly read-only"
    );
    assert!(
        !agents_skills.join("autopilot").exists(),
        "doctor must not create autopilot skill"
    );

    // Running a common post-update command (`pdd autopilot`) completes the handoff cleanly.
    let (code, _, err) = text(&pdd(&sb.project, &env, &["autopilot", "--json"]));
    assert_eq!(code, Some(0), "{err}");
    assert!(
        agents_skills.join("autopilot/SKILL.md").is_file(),
        "handoff must install /autopilot"
    );
    assert!(
        !agents_skills.join("pdd-autopilot").exists(),
        "handoff must remove retired pdd-autopilot"
    );
}

#[test]
fn doctor_counts_providers_from_local_accounts_state() {
    let home = tempfile::tempdir().unwrap();
    let state = home.path().join("state");
    fs::create_dir(&state).unwrap();
    fs::write(
        state.join("accounts-state.json"),
        json!({
            "version": 1,
            "enrolled": true,
            "providers": ["codex", "codex", "unsupported"],
            "active": {
                "codex": {"account_id": "fixture-codex"},
                "claude": {"account_id": "fixture-claude"},
                "agy": {"account_id": ""}
            },
            "cooling": {}
        })
        .to_string(),
    )
    .unwrap();

    let cloud = EphemeralCloudOkStub::start();
    let env = [
        ("HOME".into(), s(home.path())),
        ("PDD_STATE_DIR".into(), s(&state)),
        ("PATH".into(), s(home.path())),
        ("PDD_NO_UPDATE_CHECK".into(), "1".into()),
        ("PDD_ACCOUNTS_URL".into(), cloud.origin.clone()),
    ]
    .into();
    let output = pdd(home.path(), &env, &["doctor", "--json"]);
    let report: Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|_| panic!("{}", String::from_utf8_lossy(&output.stderr)));
    assert_eq!(report["checks"]["cloud_access"]["enrolled_accounts"], 2);
}

#[test]
fn uninstall_recognizes_the_embedded_runner_bundle() {
    let home = tempfile::tempdir().unwrap();
    let env = [("HOME".into(), home.path().display().to_string())].into();
    let runner = pdd_runtime::runners::materialize_embedded_runner(&env, "hosted-context.mjs")
        .expect("materialize the actual runner bundle");
    let bundle = runner.parent().unwrap();
    let foreign = bundle.join("notes.txt");
    fs::write(&foreign, "keep").unwrap();
    let managed = fs::read_dir(bundle)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path != &foreign)
        .collect::<Vec<_>>();
    assert!(managed.contains(&runner));

    let output = pdd(home.path(), &env, &["uninstall", "--yes"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(fs::read_to_string(&foreign).unwrap(), "keep");
    for path in managed {
        assert!(!path.exists(), "retained managed runner {}", path.display());
    }
}

#[test]
fn doctor_warns_init_refreshes_repo_and_setup_refreshes_global_pdd_blocks() {
    let sb = sandbox();
    let repo = sb.root.join("repo");
    fs::create_dir_all(&repo).unwrap();
    git_init(&repo, &sb);

    let stale_repo = concat!(
        "# Custom repo header\n\n",
        "<!-- pdd:start -->\n",
        "Use `pdd run` and `pdd workflow run` and `RUNBOOK.md` and `/pdd-prompting`.\n",
        "<!-- pdd:end -->\n\n",
        "# Custom repo footer\n",
    );
    let stale_codex = concat!(
        "# Custom Codex header\n\n",
        "<!-- pdd:start -->\n",
        "Use `pdd run` and `$pdd-feature`.\n",
        "<!-- pdd:end -->\n\n",
        "# Custom Codex footer\n",
    );
    let stale_agents = concat!(
        "# Custom shared agents header\n\n",
        "<!-- pdd:start -->\n",
        "Follow `RUNBOOK.md`.\n",
        "<!-- pdd:end -->\n\n",
        "# Custom shared agents footer\n",
    );

    write(&repo.join("AGENTS.md"), stale_repo);
    write(&sb.home.join(".codex/AGENTS.md"), stale_codex);
    write(&sb.home.join(".agents/AGENTS.md"), stale_agents);

    let env = sb.env(&[("PDD_SETUP_NO_INSTALL", "1")]);

    // 1. `pdd doctor` detects stale repo + global blocks, exits 1, and leaves all files untouched.
    let (code, out, err) = text(&pdd(&repo, &env, &["doctor"]));
    assert_eq!(code, Some(1), "out={out}\nerr={err}");
    assert!(out.contains("⚠ Instructions"), "{out}");
    assert!(out.contains("AGENTS.md"), "{out}");
    assert!(out.contains("pdd run"), "{out}");
    assert!(out.contains("pdd workflow run"), "{out}");
    assert!(out.contains("RUNBOOK.md"), "{out}");
    assert!(out.contains("pdd-prompting"), "{out}");
    assert!(out.contains("fix: pdd init"), "{out}");
    assert!(out.contains("~/.codex/AGENTS.md"), "{out}");
    assert!(out.contains("~/.agents/AGENTS.md"), "{out}");
    assert!(out.contains("fix: pdd setup"), "{out}");
    assert_eq!(read(&repo.join("AGENTS.md")), stale_repo);
    assert_eq!(read(&sb.home.join(".codex/AGENTS.md")), stale_codex);
    assert_eq!(read(&sb.home.join(".agents/AGENTS.md")), stale_agents);

    // 2. `pdd setup --update` refreshes ONLY global blocks in place, never touches repo or undetected Claude.
    let (code, out, err) = text(&pdd(&repo, &env, &["setup", "--update"]));
    assert_eq!(code, Some(0), "out={out}\nerr={err}");
    assert_eq!(
        read(&sb.home.join(".codex/AGENTS.md")),
        format!("# Custom Codex header\n\n{PDD_BLOCK}\n\n# Custom Codex footer\n")
    );
    assert_eq!(
        read(&sb.home.join(".agents/AGENTS.md")),
        format!("# Custom shared agents header\n\n{PDD_BLOCK}\n\n# Custom shared agents footer\n")
    );
    assert!(!sb.home.join(".claude/CLAUDE.md").exists());
    assert_eq!(read(&repo.join("AGENTS.md")), stale_repo);

    // 3. `pdd init` refreshes ONLY the repo block in place, preserving custom lines above/below.
    //    Re-introduce a stale global block first to confirm `pdd init` warns read-only on stderr without mutating it.
    write(&sb.home.join("AGENTS.md"), stale_agents);
    let (code, out, err) = text(&pdd(&repo, &env, &["init"]));
    assert_eq!(code, Some(0), "out={out}\nerr={err}");
    assert_eq!(
        read(&repo.join("AGENTS.md")),
        format!("# Custom repo header\n\n{PDD_BLOCK}\n\n# Custom repo footer\n")
    );
    assert!(
        err.contains("stale PDD instruction block")
            && err.contains("~/AGENTS.md")
            && err.contains("pdd setup"),
        "expected read-only global warning on stderr, got: {err}"
    );
    assert_eq!(read(&sb.home.join("AGENTS.md")), stale_agents);

    // 4. Refresh remaining stale global block via `pdd setup --update`, then verify `pdd doctor --json` instructions is ok.
    let (code, _, err) = text(&pdd(&repo, &env, &["setup", "--update"]));
    assert_eq!(code, Some(0), "{err}");
    assert_eq!(
        read(&sb.home.join("AGENTS.md")),
        format!("# Custom shared agents header\n\n{PDD_BLOCK}\n\n# Custom shared agents footer\n")
    );

    let (_, json_out, err) = text(&pdd(&repo, &env, &["doctor", "--json"]));
    let report: Value = serde_json::from_str(&json_out)
        .unwrap_or_else(|e| panic!("invalid json ({e}): {json_out}\n{err}"));
    assert_eq!(
        report["checks"]["instructions"]["status"], "ok",
        "{json_out}"
    );
    assert!(
        report["findings"]
            .as_array()
            .unwrap()
            .iter()
            .all(|f| f["check"] != "instructions"),
        "{json_out}"
    );
}

#[cfg(unix)]
#[test]
fn doctor_handles_non_utf8_ambient_env_without_panicking() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;

    let cloud = EphemeralCloudOkStub::start();
    let home = tempfile::tempdir().unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(["doctor", "--json"])
        .current_dir(home.path())
        .env("HOME", home.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_ACCOUNTS_URL", &cloud.origin)
        .env(
            "NON_UTF8_AMBIENT_SECRET",
            OsStr::from_bytes(b"raw\xff\xfeval"),
        )
        .output()
        .expect("run pdd doctor with non-utf8 env");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        matches!(out.status.code(), Some(0 | 1)),
        "doctor panicked or failed unexpectedly: status={:?} stderr={stderr}",
        out.status
    );
    let parsed: Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("invalid json ({e}): stdout={stdout} stderr={stderr}"));
    assert_eq!(
        parsed["checks"]["cloud_access"]["reachability"]["status"],
        "ok"
    );
}

#[cfg(unix)]
#[test]
fn doctor_fails_closed_on_non_utf8_pdd_accounts_url_without_falling_back() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;

    let cloud = EphemeralCloudOkStub::start();
    let home = tempfile::tempdir().unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(["doctor", "--json"])
        .current_dir(home.path())
        .env("HOME", home.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        // Valid fallback PDD_CLOUD_URL must NOT be used when PDD_ACCOUNTS_URL is non-UTF-8.
        .env("PDD_CLOUD_URL", &cloud.origin)
        .env(
            "PDD_ACCOUNTS_URL",
            OsStr::from_bytes(b"https://accounts.example.invalid/\xff\xfe"),
        )
        .output()
        .expect("run pdd doctor with non-utf8 PDD_ACCOUNTS_URL");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        out.status.code(),
        Some(1),
        "non-UTF-8 PDD_ACCOUNTS_URL must fail closed with exit 1: stdout={stdout} stderr={stderr}"
    );
    let parsed: Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("invalid json ({e}): stdout={stdout} stderr={stderr}"));
    assert_eq!(parsed["checks"]["cloud_access"]["status"], "warn");
    assert_eq!(
        parsed["checks"]["cloud_access"]["accounts_url"],
        "[redacted]"
    );
    assert_eq!(
        parsed["checks"]["cloud_access"]["reachability"]["status"],
        "skipped"
    );
    let findings = parsed["findings"].as_array().unwrap();
    assert!(
        findings
            .iter()
            .any(|f| f["code"] == "cloud-accounts-url-invalid"),
        "expected cloud-accounts-url-invalid finding: {stdout}"
    );
}

#[test]
fn binary_status_instruction_files_and_draw_card_repair() {
    let dir = tempfile::tempdir().unwrap();
    assert!(Command::new("git")
        .args(["init", "-q"])
        .current_dir(dir.path())
        .status()
        .unwrap()
        .success());
    fs::write(
        dir.path().join("CLAUDE.md"),
        format!("{}\n", pdd_core::status::PDD_BLOCK),
    )
    .unwrap();
    fs::write(
        dir.path().join("AGENTS.md"),
        "<!-- pdd:start -->\nStale block\n<!-- pdd:end -->\n",
    )
    .unwrap();
    let status_out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(["status", "--json"])
        .current_dir(dir.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .expect("run pdd status --json");
    assert_eq!(status_out.status.code(), Some(0));
    let parsed: Value = serde_json::from_slice(&status_out.stdout).expect("status json");
    let files = parsed["instruction_files"]
        .as_array()
        .expect("instruction_files");
    assert_eq!(files[0]["file"], "CLAUDE.md");
    assert_eq!(files[0]["status"], "current");
    assert_eq!(files[1]["file"], "AGENTS.md");
    assert_eq!(files[1]["status"], "outdated");

    // Nested prompt with broken flat `.pdd/cards/` link + unrelated `.ui.svg` under `.pdd/cards/`.
    let nested_dir = dir.path().join("prompts/orders");
    fs::create_dir_all(&nested_dir).unwrap();
    let prompt_path = nested_dir.join("create.prompt.md");
    fs::write(
        &prompt_path,
        concat!(
            "# Create order\n\n",
            "Creates an order.\n\n",
            "![Preview](../.pdd/cards/demo.ui.svg)\n\n",
            "![Broken flat](../.pdd/cards/create.prompt.svg)\n\n",
            "<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n",
            "## Interface\n\n",
            "| Operation | Takes | Returns | Errors | Calls |\n",
            "|---|---|---|---|---|\n",
            "| `create` | `id: text` | `ok: bool` | none | none |\n\n",
            "</details>\n",
        ),
    )
    .unwrap();
    let draw_out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(["draw", "prompts/orders/create.prompt.md"])
        .current_dir(dir.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .expect("run pdd draw");
    assert_eq!(
        draw_out.status.code(),
        Some(0),
        "pdd draw failed: stdout={} stderr={}",
        String::from_utf8_lossy(&draw_out.stdout),
        String::from_utf8_lossy(&draw_out.stderr)
    );
    let updated = fs::read_to_string(&prompt_path).unwrap();
    assert!(
        updated.contains("![Preview](../.pdd/cards/demo.ui.svg)"),
        "must preserve .ui.svg under .pdd/cards/: {updated}"
    );
    assert!(
        updated.contains("(../../.pdd/cards/orders/create.prompt.svg)"),
        "must rewrite broken flat card link to canonical nested path: {updated}"
    );
    assert!(
        !updated.contains("(../.pdd/cards/create.prompt.svg)"),
        "stale flat card link must be removed: {updated}"
    );
    assert_eq!(
        updated.matches("![").count(),
        2,
        "must not duplicate card links: {updated}"
    );
}
