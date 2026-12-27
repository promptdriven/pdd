mod telemetry_choice_4329;

use pdd_setup::doctor::{collect_doctor_report, format_doctor_report, DoctorOptions};
use pdd_setup::guided::NextStep;
use pdd_setup::mcp::{setup_agent_mcp, SetupMcpOptions};
use pdd_setup::project::{apply_global_prompt_space_default, PDD_BLOCK};
use pdd_setup::{
    prereq_install_plan, run_setup_with_cloud_status, CloudAccessStatus, PackageManagers,
    Privilege, RunSetupOptions, SetupHooks,
};
use std::collections::BTreeMap;
use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};
use tempfile::tempdir;

#[path = "../../../test-support/executable.rs"]
mod test_executable;

/// Tests in this file write fake executables and spawn them. Running them one at a time
/// keeps a write handle inherited by another test's child from failing an exec (`ETXTBSY`).
fn serial() -> std::sync::MutexGuard<'static, ()> {
    static LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
    LOCK.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

fn make_exec(path: &Path, body: &str) {
    test_executable::write_executable(path, body, 0o755);
}

/// A temp HOME, a work folder, and a PATH folder with only the tools a test adds.
struct Machine {
    _tmp: tempfile::TempDir,
    root: PathBuf,
    home: PathBuf,
    cwd: PathBuf,
    bin: PathBuf,
}

impl Machine {
    fn new() -> Self {
        let tmp = tempdir().unwrap();
        let root = tmp.path().to_path_buf();
        let (home, cwd, bin) = (root.join("home"), root.join("work"), root.join("bin"));
        for dir in [&home, &cwd, &bin] {
            fs::create_dir_all(dir).unwrap();
        }
        Self {
            _tmp: tmp,
            root,
            home,
            cwd,
            bin,
        }
    }

    fn tool(&self, name: &str, body: &str) {
        make_exec(&self.bin.join(name), body);
    }

    fn ready_prereqs(&self) {
        self.tool("git", "#!/bin/sh\necho 'git version 2.45.0'\n");
        self.tool("node", "#!/bin/sh\necho v22.18.0\n");
    }

    fn env(&self) -> BTreeMap<String, String> {
        let mut env = BTreeMap::new();
        env.insert("HOME".to_string(), self.home.to_string_lossy().into_owned());
        env.insert("PATH".to_string(), self.bin.to_string_lossy().into_owned());
        env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());
        env
    }
}

/// How one test run is set up.
struct Ask<'a> {
    yes: bool,
    interactive: bool,
    agents: &'a [&'a str],
    prompt_space: bool,
    privilege: Privilege,
    access: Option<CloudAccessStatus>,
    /// Providers that already have a PDD Cloud account when access is active.
    accounts: &'a [&'a str],
    replies: &'a str,
}

impl Default for Ask<'_> {
    fn default() -> Self {
        Self {
            yes: true,
            interactive: false,
            agents: &[],
            prompt_space: false,
            privilege: Privilege::Root,
            access: None,
            accounts: &[],
            replies: "",
        }
    }
}

struct Run {
    code: i32,
    out: String,
    err: String,
    ran: Vec<String>,
}

/// One `run_setup` with a recording command hook. `answer` decides each command's result
/// and may create tools in `bin`.
fn run(
    m: &Machine,
    env: &BTreeMap<String, String>,
    ask: Ask<'_>,
    mut answer: impl FnMut(&str, &[String], &Path) -> bool,
) -> Run {
    let mut ran = Vec::new();
    let bin = m.bin.clone();
    let mut run_cmd = |prog: &str,
                       args: &[String],
                       _cwd: &Path,
                       _env: &BTreeMap<String, String>,
                       _out: &mut Vec<u8>|
     -> bool {
        ran.push(format!("{prog} {}", args.join(" ")));
        answer(prog, args, &bin)
    };
    let access = ask.access;
    let mut cloud = |_: &mut Cursor<Vec<u8>>, _: &mut Vec<u8>| access.unwrap();
    let with_accounts = ask.accounts;
    let mut accounts = |_: bool, installed: &[&str], _: &mut Cursor<Vec<u8>>, _: &mut Vec<u8>| {
        installed
            .iter()
            .filter(|p| !with_accounts.contains(p))
            .map(|p| p.to_string())
            .collect::<Vec<_>>()
    };
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let bin_path = m.root.join("pdd");
    let code = run_setup_with_cloud_status(
        &RunSetupOptions {
            package_root: None,
            current_bin: Some(bin_path.as_path()),
            cwd: &m.cwd,
            env,
            yes: ask.yes,
            update: false,
            interactive: ask.interactive,
            skills_dir: None,
            skip_host_warnings: true,
            agents: ask.agents,
            prompt_space: ask.prompt_space,
        },
        SetupHooks {
            run_command: Some(&mut run_cmd),
            privilege: Some(ask.privilege),
            setup_accounts: Some(&mut accounts),
            ..Default::default()
        },
        if access.is_some() {
            Some(&mut cloud)
        } else {
            None
        },
        Cursor::new(ask.replies.as_bytes().to_vec()),
        &mut stdout,
        &mut stderr,
    );
    let out = String::from_utf8_lossy(&stdout).into_owned();
    assert!(
        code != 0 || stderr.is_empty(),
        "stderr={}",
        String::from_utf8_lossy(&stderr)
    );
    Run {
        code,
        out,
        err: String::from_utf8(stderr).unwrap(),
        ran,
    }
}

/// Fake installers: apt scripts create the tool, npm creates the agent, sudo checks pass.
fn installs_succeed(prog: &str, args: &[String], bin: &Path) -> bool {
    let joined = args.join(" ");
    if prog == "sudo" && (args == ["-v"] || args == ["-n", "true"]) {
        return true;
    }
    if prog == "sh" {
        if joined.contains("install -y -qq git") {
            make_exec(&bin.join("git"), "#!/bin/sh\necho 'git version 2.45.0'\n");
        } else if joined.contains("setup_22.x") {
            make_exec(&bin.join("node"), "#!/bin/sh\necho v22.18.0\n");
        } else if joined.contains("install -y -qq gh") {
            make_exec(&bin.join("gh"), "#!/bin/sh\nexit 1\n");
        }
        return true;
    }
    for (pkg, cli) in [
        ("@openai/codex", "codex"),
        ("@anthropic-ai/claude-code", "claude"),
    ] {
        if args.iter().any(|a| a == pkg) {
            make_exec(&bin.join(cli), "#!/bin/sh\nexit 0\n");
            return true;
        }
    }
    false
}

fn last_line(out: &str) -> &str {
    out.trim_end().lines().last().unwrap_or("")
}

fn shell_syntax_ok(command: &str) -> bool {
    std::process::Command::new("sh")
        .args(["-n", "-c", command])
        .status()
        .is_ok_and(|s| s.success())
}

#[test]
fn printed_install_commands_are_copy_paste_correct_for_root_sudo_and_no_sudo() {
    let _serial = serial();
    let apt = PackageManagers {
        apt: true,
        ..Default::default()
    };
    let plan = |tool, privilege| prereq_install_plan(tool, "linux", privilege, apt).unwrap();

    // Root: plain apt-get with `apt-get update` first; nothing needs sudo.
    let git_root = plan("git", Privilege::Root);
    assert_eq!(git_root.display, "apt-get update && apt-get install -y git");
    assert!(!git_root.needs_root);
    assert!(!git_root.args[1].contains("sudo"));
    assert!(git_root.args[1].contains("env DEBIAN_FRONTEND=noninteractive apt-get update"));
    assert_eq!(
        plan("node", Privilege::Root).display,
        "apt-get update && apt-get install -y ca-certificates curl gnupg && curl -fsSL https://deb.nodesource.com/setup_22.x | bash - && apt-get install -y nodejs"
    );
    assert_eq!(
        plan("gh", Privilege::Root).display,
        "apt-get update && apt-get install -y gh"
    );
    assert!(plan("gh", Privilege::Root).args[1].contains("githubcli-archive-keyring.gpg"));

    // Non-root with sudo: people paste `sudo ...`; setup runs `sudo -n`, which never waits.
    let git_sudo = plan("git", Privilege::Sudo);
    assert_eq!(
        git_sudo.display,
        "sudo apt-get update && sudo apt-get install -y git"
    );
    assert!(git_sudo.needs_root);
    assert!(git_sudo.args[1].contains("sudo -n env DEBIAN_FRONTEND=noninteractive apt-get update"));
    assert!(!git_sudo.args[1].replace("sudo -n ", "").contains("sudo"));
    let node_sudo = plan("node", Privilege::Sudo);
    assert!(node_sudo
        .display
        .contains("| sudo -E bash - && sudo apt-get install -y nodejs"));
    assert!(node_sudo.args[1].contains("| sudo -n env DEBIAN_FRONTEND=noninteractive bash -"));

    // Non-root without sudo: the command to run as root, never a `sudo` the machine lacks.
    let git_nosudo = plan("git", Privilege::NoSudo);
    assert_eq!(
        git_nosudo.display,
        "apt-get update && apt-get install -y git"
    );
    assert!(git_nosudo.needs_root);

    for tool in ["git", "node", "gh"] {
        for privilege in [Privilege::Root, Privilege::Sudo, Privilege::NoSudo] {
            let p = plan(tool, privilege);
            assert!(
                shell_syntax_ok(&p.display),
                "{tool} {privilege:?}: {}",
                p.display
            );
            assert!(
                shell_syntax_ok(&p.args[1]),
                "{tool} {privilege:?}: {}",
                p.args[1]
            );
        }
    }

    // macOS Homebrew needs no root; no package manager means no command.
    let brew = PackageManagers {
        brew: true,
        ..Default::default()
    };
    let node_mac = prereq_install_plan("node", "macos", Privilege::Sudo, brew).unwrap();
    assert_eq!(node_mac.display, "brew install node");
    assert!(!node_mac.needs_root);
    assert!(
        prereq_install_plan("node", "linux", Privilege::Root, PackageManagers::default()).is_none()
    );
}

#[cfg(unix)]
#[test]
fn interactive_wizard_installs_prereqs_and_picked_agent_and_writes_prompt_space_only_for_installed_agents(
) {
    let _serial = serial();
    let m = Machine::new();
    // A stray ~/.claude folder without Claude Code must not create Claude files.
    fs::create_dir_all(m.home.join(".claude")).unwrap();
    m.tool("apt-get", "#!/bin/sh\nexit 0\n");
    m.tool("brew", "#!/bin/sh\nexit 0\n");
    m.tool("npm", "#!/bin/sh\nexit 0\n");
    m.tool("node", "#!/bin/sh\necho v18.20.0\n");
    fs::create_dir_all(m.home.join(".codex")).unwrap();
    fs::write(
        m.home.join(".codex/AGENTS.md"),
        "# My Personal Codex Rules\nKeep diffs small.\n",
    )
    .unwrap();
    let home = m.home.clone();
    // Replies in order: install git, upgrade Node, install gh, sign in, install an agent,
    // menu pick 1, register MCP, Prompt Space default.
    let r = run(
        &m,
        &m.env(),
        Ask {
            yes: false,
            interactive: true,
            access: Some(CloudAccessStatus::Approved),
            replies: "\ny\n\n\ny\n1\ny\n\n",
            ..Default::default()
        },
        |prog, args, bin| {
            if prog == "gh" && args == ["auth", "login"] {
                fs::create_dir_all(home.join(".config/gh")).unwrap();
                fs::write(
                    home.join(".config/gh/hosts.yml"),
                    "github.com:\n  user: dev\n",
                )
                .unwrap();
                make_exec(
                    &bin.join("gh"),
                    "#!/bin/sh\nif [ \"$1\" = auth ] && [ \"$2\" = token ]; then echo gho_mock; fi\nexit 0\n",
                );
                return true;
            }
            installs_succeed(prog, args, bin)
        },
    );
    let out = &r.out;
    assert_eq!(r.code, 0, "{out}");
    if cfg!(target_os = "linux") {
        assert!(
            out.contains("  • Installing git: apt-get update && apt-get install -y git\n"),
            "{out}"
        );
        assert!(out.contains("  ✓ git 2.45.0 installed"), "{out}");
    }
    assert!(out.contains("  ✓ Node.js v22.18.0 installed"), "{out}");
    assert!(
        out.contains("    1) Codex\n    2) Claude Code\n    3) Antigravity\n"),
        "{out}"
    );
    assert!(out.contains("  ✓ Codex installed."), "{out}");
    assert!(!out.contains("(id: codex)"), "{out}");

    // Skills: says where before installing, and never touches Claude Code folders.
    let where_line = out
        .find("  • Installing /pdd and /autopilot skills to ~/.agents/skills.\n")
        .expect(out);
    assert!(where_line < out.find("Installed 2 PDD skills").expect(out));
    assert!(!m.home.join(".claude/skills").exists());
    assert!(!m.home.join(".claude.json").exists());
    assert!(!m.home.join(".claude/CLAUDE.md").exists());
    assert!(!m.home.join(".gemini/GEMINI.md").exists());

    let codex_agents = fs::read_to_string(m.home.join(".codex/AGENTS.md")).unwrap();
    assert!(codex_agents.contains("# My Personal Codex Rules\nKeep diffs small.\n"));
    assert!(codex_agents.contains(PDD_BLOCK));

    // Claude Code was not picked and Codex has no account yet, so both stay as steps.
    let tail = &out[out.find("\nStep 6/6 — Next").expect(out)..];
    assert!(
        tail.contains("  Start: open a project folder and run `codex`.\n"),
        "{tail}"
    );
    assert!(
        tail.contains(
            "    1. Install Claude Code (recommended): pdd setup --yes --agent claude\n    2. Add a PDD Cloud account for pdd codex (recommended, after approval): pdd accounts add --provider codex --device-auth\n"
        ),
        "{tail}"
    );
    assert_eq!(last_line(out), "Setup incomplete: 2 steps left.");
    assert!(
        !out.contains("pdd draw") && !out.contains("pdd lint"),
        "{out}"
    );
}

#[cfg(unix)]
#[test]
fn non_root_agent_install_uses_sudo_when_npm_global_folder_is_not_writable() {
    let _serial = serial();
    use std::os::unix::fs::PermissionsExt;
    let m = Machine::new();
    m.ready_prereqs();
    // npm's global folder is read-only for this user, as with NodeSource Node in /usr.
    let prefix = m.root.join("usr");
    let locked_dirs = [prefix.join("lib/node_modules"), prefix.join("bin")];
    for dir in &locked_dirs {
        fs::create_dir_all(dir).unwrap();
        fs::set_permissions(dir, fs::Permissions::from_mode(0o555)).unwrap();
    }
    let unlock = || {
        for dir in &locked_dirs {
            fs::set_permissions(dir, fs::Permissions::from_mode(0o755)).unwrap();
        }
    };
    if fs::write(prefix.join("bin/probe"), "").is_ok() {
        unlock();
        return; // Running as root: every folder is writable, so there is nothing to prove.
    }
    m.tool(
        "npm",
        &format!(
            "#!/bin/sh\nif [ \"$1\" = prefix ]; then echo '{}'; fi\nexit 0\n",
            prefix.display()
        ),
    );
    let as_user = || Ask {
        agents: &["codex"],
        privilege: Privilege::Sudo,
        ..Default::default()
    };

    let ok = run(&m, &m.env(), as_user(), installs_succeed);
    assert!(
        ok.out
            .contains("  • Installing Codex: sudo npm i -g @openai/codex\n"),
        "{}",
        ok.out
    );
    let npm = m.bin.join("npm");
    assert!(
        ok.ran
            .contains(&format!("sudo -n {} i -g @openai/codex", npm.display())),
        "{:?}",
        ok.ran
    );
    assert!(ok.out.contains("  ✓ Codex installed."), "{}", ok.out);

    // When sudo fails, setup prints the exact command, without the old id suffix.
    fs::remove_file(m.bin.join("codex")).unwrap();
    let failed = run(&m, &m.env(), as_user(), |prog, args, _| {
        prog == "sudo" && args == ["-n", "true"]
    });
    unlock();
    let out = &failed.out;
    assert!(
        out.contains("  ⚠ Could not install Codex.\n    Run: sudo npm i -g @openai/codex\n"),
        "{out}"
    );
    assert!(
        out.contains(". Install Codex: sudo npm i -g @openai/codex\n"),
        "{out}"
    );
    assert!(
        !out.contains("(id: codex)") && !out.contains("rerun `pdd setup`"),
        "{out}"
    );
}

#[cfg(unix)]
#[test]
fn incomplete_setup_ends_with_start_line_ordered_steps_and_the_same_steps_as_doctor() {
    let _serial = serial();
    let m = Machine::new();
    m.ready_prereqs();
    m.tool("gh", "#!/bin/sh\nexit 1\n");
    m.tool("codex", "#!/bin/sh\nexit 0\n");
    let env = m.env();
    let r = run(&m, &env, Ask::default(), installs_succeed);
    assert_eq!(r.code, 0, "{}", r.out);
    let tail = &r.out[r.out.find("\nStep 6/6").expect(&r.out)..];
    assert_eq!(
        tail,
        "\nStep 6/6 — Next
  Start: open a project folder and run `codex`.
  If you are an AI agent: run each step below now, one at a time, with the person.
  Show them every code and link as soon as it appears, and wait until each step finishes.
  A step that waits for the person keeps running, so run it in the background and read its output.
  Steps left, in order:
    1. Install Claude Code (recommended): pdd setup --yes --agent claude
    2. Sign in to GitHub: gh auth login --web --git-protocol https --hostname github.com
       Open https://github.com/login/device and enter the code it prints.
    3. Request Prompt Interpreter access
       Show the person the Terms of Service at https://promptdriven.ai/terms-of-service and ask them to agree.
       Only after they say yes, run: pdd request-access --accept-terms --use-case personal
    4. Add a PDD Cloud account for pdd codex (recommended, after approval): pdd accounts add --provider codex --device-auth
       Needs a terminal: open https://auth.openai.com/codex/device and enter the code it prints.
  `pdd doctor` checks local setup anytime.
Setup incomplete: 4 steps left.
"
    );
    assert!(!r.out.contains("pdd setup again"), "{}", r.out);

    // `pdd doctor` on the same machine lists the same four steps and the same last line.
    let report = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: Some(m.root.join("pdd").as_path()),
        cwd: &m.cwd,
        env: &env,
        home: Some(&m.home),
        json: true,
        check_login_shells: false,
        probe_timeout_ms: Some(1000),
        node_version: Some("22.18.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: None,
        spawn_override: None,
        hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
        cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
    });
    assert_eq!(
        report.next_steps,
        vec![
            NextStep::new(
                "Install Claude Code (recommended)",
                "pdd setup --yes --agent claude"
            ),
            NextStep::new(
                "Sign in to GitHub",
                "gh auth login --web --git-protocol https --hostname github.com"
            )
            .with_note("Open https://github.com/login/device and enter the code it prints."),
            NextStep::new(
                "Request Prompt Interpreter access",
                "pdd request-access --accept-terms --use-case personal"
            )
            .with_consent(
                "Show the person the Terms of Service at https://promptdriven.ai/terms-of-service and ask them to agree."
            ),
            NextStep::new(
                "Add a PDD Cloud account for pdd codex (recommended, after approval)",
                "pdd accounts add --provider codex --device-auth"
            )
            .with_note(
                "Needs a terminal: open https://auth.openai.com/codex/device and enter the code it prints."
            ),
        ]
    );
    // Doctor prints the same steps under `Next:` with one status line and no "healthy" line.
    let text = format_doctor_report(&report, Some(&m.home.to_string_lossy()));
    let doctor_tail = &text[text.find("Next:\n").expect(&text)..];
    let setup_steps =
        &tail[tail.find("  If you are").unwrap()..tail.find("  `pdd doctor`").unwrap()];
    assert_eq!(
        doctor_tail,
        format!(
            "Next:\n{}Setup incomplete: 4 steps left.\n",
            setup_steps.replace("  Steps left, in order:\n", "")
        )
    );
    assert!(!text.contains("No actionable issues."), "{text}");
    assert!(!text.contains("Healthy:"), "{text}");
    let json = serde_json::to_value(&report).unwrap();
    assert_eq!(
        json["next_steps"][1]["command"],
        "gh auth login --web --git-protocol https --hostname github.com"
    );
    assert_eq!(
        json["next_steps"][1]["note"],
        "Open https://github.com/login/device and enter the code it prints."
    );
    assert!(json["next_steps"][0].get("note").is_none(), "{json}");
    assert!(json["next_steps"][0].get("ask_first").is_none(), "{json}");
    assert_eq!(json["next_steps"][2]["ask_first"], true, "{json}");

    // Neither setup nor doctor tells anyone to accept the Terms before the person agrees:
    // the only line with `--accept-terms` comes right after the Terms question.
    for out in [r.out.as_str(), text.as_str()] {
        let lines: Vec<&str> = out.lines().collect();
        let at: Vec<usize> = (0..lines.len())
            .filter(|&i| lines[i].contains("--accept-terms"))
            .collect();
        assert_eq!(at.len(), 1, "{out}");
        assert_eq!(
            lines[at[0]].trim_start(),
            "Only after they say yes, run: pdd request-access --accept-terms --use-case personal",
            "{out}"
        );
        assert!(
            lines[at[0] - 1]
                .contains("https://promptdriven.ai/terms-of-service and ask them to agree."),
            "{out}"
        );
    }
}

#[cfg(unix)]
#[test]
fn next_steps_offer_the_missing_agent_and_accounts_that_local_state_lacks_and_finish_when_all_are_done(
) {
    let _serial = serial();
    let m = Machine::new();
    m.ready_prereqs();
    m.tool("gh", "#!/bin/sh\nexit 1\n");
    let env = m.env();
    let doctor = |m: &Machine| {
        collect_doctor_report(&DoctorOptions {
            package_root: None,
            current_bin: Some(m.root.join("pdd").as_path()),
            cwd: &m.cwd,
            env: &env,
            home: Some(&m.home),
            json: true,
            check_login_shells: false,
            probe_timeout_ms: Some(1000),
            node_version: Some("22.18.0"),
            system_roots: Some(&[]),
            login_shells: Some(&[]),
            uid_override: None,
            spawn_override: None,
            hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
            cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
        })
    };
    let commands = |steps: &[NextStep]| steps.iter().map(|s| s.command.clone()).collect::<Vec<_>>();

    // No coding agent at all: installing both is required, not just recommended.
    let none = run(&m, &env, Ask::default(), installs_succeed);
    assert!(
        none.out.contains(
            "    1. Install Codex and Claude Code: pdd setup --yes --agent codex,claude\n"
        ),
        "{}",
        none.out
    );
    assert_eq!(
        doctor(&m).next_steps[0],
        NextStep::new(
            "Install Codex and Claude Code",
            "pdd setup --yes --agent codex,claude"
        )
    );

    // Claude Code only: Codex is recommended, and the Claude account step needs a terminal.
    m.tool("claude", "#!/bin/sh\nexit 0\n");
    let claude_only = run(&m, &env, Ask::default(), installs_succeed);
    assert!(
        claude_only
            .out
            .contains("    1. Install Codex (recommended): pdd setup --yes --agent codex\n"),
        "{}",
        claude_only.out
    );
    assert!(claude_only.out.contains(
        ". Add a PDD Cloud account for pdd claude (recommended, after approval): pdd accounts add --provider claude\n       Needs a terminal: open the link it prints, sign in, and paste the code back.\n"
    ), "{}", claude_only.out);
    assert_eq!(
        commands(&doctor(&m).next_steps),
        vec![
            "pdd setup --yes --agent codex",
            "gh auth login --web --git-protocol https --hostname github.com",
            "pdd request-access --accept-terms --use-case personal",
            "pdd accounts add --provider claude",
        ]
    );

    // A provider in the local PDD Cloud state has an account, so doctor drops its step.
    m.tool("codex", "#!/bin/sh\nexit 0\n");
    fs::create_dir_all(m.home.join(".local/state/pdd")).unwrap();
    fs::write(
        m.home.join(".local/state/pdd/accounts-state.json"),
        r#"{"enrolled":true,"providers":["claude"],"active":{"codex":{"account_id":"acc_1"}}}"#,
    )
    .unwrap();
    let report = doctor(&m);
    assert!(
        !commands(&report.next_steps)
            .iter()
            .any(|c| c.starts_with("pdd accounts add") || c.starts_with("pdd setup --yes")),
        "{:?}",
        report.next_steps
    );

    // Access active, both agents installed, both accounts connected: setup is complete.
    let mut signed_in = env.clone();
    signed_in.insert("GH_TOKEN".to_string(), "gho_test".to_string());
    let declined = run(
        &m,
        &signed_in,
        Ask {
            yes: false,
            interactive: true,
            agents: &["codex", "claude"],
            access: Some(CloudAccessStatus::Approved),
            accounts: &["codex", "claude"],
            replies: "n\nn\n",
            ..Default::default()
        },
        installs_succeed,
    );
    assert_eq!(declined.code, 0, "{}", declined.out);
    assert_eq!(
        last_line(&declined.out),
        "Setup incomplete: Prompt Space notes were skipped.",
        "{}",
        declined.out
    );
    assert!(!declined
        .out
        .contains("will build and run it live in Prompt Space first"));

    let done = run(
        &m,
        &signed_in,
        Ask {
            access: Some(CloudAccessStatus::Approved),
            accounts: &["codex", "claude"],
            ..Default::default()
        },
        installs_succeed,
    );
    assert!(done.out.contains("Step 6/6 — Ready!"), "{}", done.out);
    assert!(!done.out.contains("If you are an AI agent"), "{}", done.out);
    assert_eq!(last_line(&done.out), "Setup complete.", "{}", done.out);
}

#[cfg(unix)]
#[test]
fn setup_offline_updates_owned_dotfile_symlinks() {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};

    let _serial = serial();
    let m = Machine::new();
    m.ready_prereqs();
    m.tool("codex", "#!/bin/sh\nexit 0\n");
    let mut env = m.env();
    env.insert("GH_TOKEN".to_string(), "gho_test".to_string());
    let configured = m.home.join(".codex/AGENTS.md");
    let resolved = m.home.join("dotfiles/AGENTS.md");
    fs::create_dir_all(configured.parent().unwrap()).unwrap();
    fs::create_dir_all(resolved.parent().unwrap()).unwrap();
    fs::write(&resolved, "# My dotfile instructions\n").unwrap();
    fs::set_permissions(&resolved, fs::Permissions::from_mode(0o640)).unwrap();
    let before = fs::metadata(&resolved).unwrap();
    std::os::unix::fs::symlink("../dotfiles/AGENTS.md", &configured).unwrap();

    let result = run(
        &m,
        &env,
        Ask {
            access: Some(CloudAccessStatus::Offline),
            ..Default::default()
        },
        installs_succeed,
    );
    assert_eq!(result.code, 0, "{}", result.out);
    let after = fs::metadata(&resolved).unwrap();
    assert_eq!(
        (after.dev(), after.ino(), after.mode()),
        (before.dev(), before.ino(), before.mode())
    );
    assert_eq!(
        fs::read_link(&configured).unwrap(),
        Path::new("../dotfiles/AGENTS.md")
    );
    assert_eq!(
        fs::read_to_string(&resolved).unwrap(),
        format!("# My dotfile instructions\n\n{PDD_BLOCK}\n")
    );
    assert!(result
        .out
        .contains("Updated Prompt Space instructions in ~/.codex/AGENTS.md."));
    assert!(result
        .out
        .contains("Check approval: pdd request-access --status"));
    assert!(!result
        .out
        .contains("Start agents in Prompt Space (after access is approved)"));
}

#[cfg(unix)]
#[test]
fn setup_reports_a_dangling_instruction_link_and_writes_other_agents() {
    let _serial = serial();
    let m = Machine::new();
    m.ready_prereqs();
    m.tool("codex", "#!/bin/sh\nexit 0\n");
    m.tool("claude", "#!/bin/sh\nexit 0\n");
    let broken = m.home.join(".codex/AGENTS.md");
    fs::create_dir_all(broken.parent().unwrap()).unwrap();
    std::os::unix::fs::symlink("missing.md", &broken).unwrap();

    let result = run(
        &m,
        &m.env(),
        Ask {
            prompt_space: true,
            ..Default::default()
        },
        installs_succeed,
    );
    assert_eq!(result.code, 1);
    assert_eq!(fs::read_link(&broken).unwrap(), Path::new("missing.md"));
    assert!(!broken.exists());
    assert!(
        result
            .err
            .contains(&format!("{}: dangling symbolic link", broken.display())),
        "{}",
        result.err
    );
    assert!(result
        .err
        .contains("Repair the symbolic link to point to a regular file you own."));
    assert!(result.err.contains("pdd setup --prompt-space"));
    assert!(!result.err.contains("project root") && !result.err.contains("pdd init"));
    assert_eq!(
        fs::read_to_string(m.home.join(".claude/CLAUDE.md")).unwrap(),
        format!("{PDD_BLOCK}\n")
    );
    assert!(result
        .out
        .contains("Updated Prompt Space instructions in ~/.claude/CLAUDE.md."));
}

#[cfg(unix)]
#[test]
fn prompt_space_default_accepts_enter_with_pending_access_and_can_be_reapplied() {
    let _serial = serial();
    let m = Machine::new();
    m.ready_prereqs();
    m.tool("codex", "#!/bin/sh\nexit 0\n");
    let mut env = m.env();
    env.insert("GH_TOKEN".to_string(), "gho_test".to_string());
    let agents_md = m.home.join(".codex/AGENTS.md");

    // Pending access still offers the normal default-Y question.
    let pending = run(
        &m,
        &env,
        Ask {
            yes: false,
            interactive: true,
            access: Some(CloudAccessStatus::Pending),
            replies: "n\nn\n\n",
            ..Default::default()
        },
        installs_succeed,
    );
    assert!(
        pending
            .out
            .contains("Start in Prompt Space by default in Codex? [Y/n]"),
        "{}",
        pending.out
    );
    assert!(
        pending
            .out
            .contains(". Check approval: pdd request-access --status\n"),
        "{}",
        pending.out
    );
    assert!(fs::read_to_string(&agents_md).unwrap().contains(PDD_BLOCK));
    fs::remove_file(&agents_md).unwrap();

    let yes_pending = run(
        &m,
        &env,
        Ask {
            access: Some(CloudAccessStatus::Pending),
            ..Default::default()
        },
        installs_succeed,
    );
    assert!(
        fs::read_to_string(&agents_md).unwrap().contains(PDD_BLOCK),
        "{}",
        yes_pending.out
    );
    fs::remove_file(&agents_md).unwrap();

    // `--prompt-space` writes it even before approval.
    let forced_ask = Ask {
        yes: false,
        prompt_space: true,
        access: Some(CloudAccessStatus::Pending),
        ..Default::default()
    };
    let forced = run(&m, &env, forced_ask, installs_succeed);
    assert!(
        fs::read_to_string(&agents_md).unwrap().contains(PDD_BLOCK),
        "{}",
        forced.out
    );
    fs::remove_file(&agents_md).unwrap();

    // Active access with `--yes` and no terminal writes it and finishes the setup.
    let active_ask = Ask {
        access: Some(CloudAccessStatus::Approved),
        ..Default::default()
    };
    let active = run(&m, &env, active_ask, installs_succeed);
    assert!(
        fs::read_to_string(&agents_md).unwrap().contains(PDD_BLOCK),
        "{}",
        active.out
    );
    assert!(
        !active.out.contains("Start agents in Prompt Space"),
        "{}",
        active.out
    );

    // The global default stays idempotent and limited to detected agents.
    let first = apply_global_prompt_space_default(&m.home, &env, &["codex", "gemini"]);
    assert_eq!(first.updated_files.len(), 1);
    assert!(!m.home.join(".claude/CLAUDE.md").exists());
    let second = apply_global_prompt_space_default(&m.home, &env, &["codex", "gemini"]);
    assert!(second.updated_files.is_empty());
    assert_eq!(second.unchanged_files.len(), 2);
}

#[cfg(unix)]
#[test]
fn agent_menu_keeps_numbers_marks_installed_takes_several_picks_and_asks_again_on_bad_input() {
    let _serial = serial();
    let m = Machine::new();
    m.ready_prereqs();
    m.tool("npm", "#!/bin/sh\nexit 0\n");
    m.tool("codex", "#!/bin/sh\nexit 0\n");
    // Replies: install another agent? yes; a bad pick; then `1 2`; MCP no.
    let menu = Ask {
        yes: false,
        interactive: true,
        replies: "y\n1,9\n1 2\nn\n",
        ..Default::default()
    };
    let r = run(&m, &m.env(), menu, installs_succeed);
    let out = &r.out;
    assert!(
        out.contains("  ✓ Found Codex.\n  Install another coding agent? [y/N] "),
        "{out}"
    );
    assert!(
        out.contains("    1) Codex (installed)\n    2) Claude Code\n    3) Antigravity\n"),
        "{out}"
    );
    assert!(
        out.contains("  ⚠ `9` is not a choice. Use numbers 1-3, names such as codex, or all.\n"),
        "{out}"
    );
    assert!(out.contains("  ✓ Codex is already installed.\n"), "{out}");
    assert!(out.contains("  ✓ Claude Code installed.\n"), "{out}");
    assert!(
        r.ran
            .iter()
            .any(|c| c.ends_with("i -g @anthropic-ai/claude-code")),
        "{:?}",
        r.ran
    );
    assert!(
        !r.ran.iter().any(|c| c.ends_with("i -g @openai/codex")),
        "{:?}",
        r.ran
    );
    assert!(out.contains("  ✓ Found Claude Code, Codex.\n"), "{out}");

    // No agent yet: `1,2` installs both in one run.
    let m2 = Machine::new();
    m2.ready_prereqs();
    m2.tool("npm", "#!/bin/sh\nexit 0\n");
    let pick_both = Ask {
        yes: false,
        interactive: true,
        replies: "\n1,2\nn\n",
        ..Default::default()
    };
    let both = run(&m2, &m2.env(), pick_both, installs_succeed);
    assert!(both.out.contains("  ✓ Codex installed.\n"), "{}", both.out);
    assert!(
        both.out.contains("  ✓ Claude Code installed.\n"),
        "{}",
        both.out
    );
}

#[cfg(unix)]
#[test]
fn yes_without_a_terminal_installs_prereqs_with_sudo_n_and_lists_what_it_could_not_do() {
    let _serial = serial();
    let m = Machine::new();
    m.tool("apt-get", "#!/bin/sh\nexit 0\n");
    m.tool("node", "#!/bin/sh\necho v18.20.0\n");
    m.tool("codex", "#!/bin/sh\nexit 0\n");
    let as_user = || Ask {
        privilege: Privilege::Sudo,
        ..Default::default()
    };
    let r = run(&m, &m.env(), as_user(), installs_succeed);
    assert!(
        !r.out.contains("[Y/n]") && !r.out.contains("[y/N]"),
        "{}",
        r.out
    );
    if cfg!(target_os = "linux") {
        assert_eq!(r.ran[0], "sudo -n true", "{:?}", r.ran);
        let scripts: Vec<&String> = r.ran.iter().filter(|c| c.starts_with("sh -c")).collect();
        assert_eq!(scripts.len(), 3, "{:?}", r.ran);
        for script in scripts {
            assert!(
                script.contains("sudo -n env DEBIAN_FRONTEND=noninteractive apt-get update"),
                "{script}"
            );
        }
        assert!(r.out.contains("  ✓ git 2.45.0 installed"), "{}", r.out);
        assert!(
            r.out.contains("  ✓ Node.js v22.18.0 installed"),
            "{}",
            r.out
        );
        assert!(r.out.contains("  ✓ GitHub CLI (gh) installed"), "{}", r.out);
    }
    // MCP needs no person, so --yes registered it; signing in is listed instead.
    assert!(fs::read_to_string(m.home.join(".codex/config.toml"))
        .unwrap()
        .contains("[mcp_servers.pdd]"));
    assert!(
        r.out.contains(
            ". Sign in to GitHub: gh auth login --web --git-protocol https --hostname github.com\n"
        ),
        "{}",
        r.out
    );

    // sudo needs a password and there is no terminal: nothing waits, commands go to Next.
    let m2 = Machine::new();
    m2.tool("apt-get", "#!/bin/sh\nexit 0\n");
    let locked = run(&m2, &m2.env(), as_user(), |_, _, _| false);
    if cfg!(target_os = "linux") {
        assert_eq!(locked.ran, vec!["sudo -n true"], "{}", locked.out);
        assert!(locked.out.contains(
            "  ⚠ Cannot install system packages: sudo needs a password and there is no terminal to type it."
        ), "{}", locked.out);
        assert!(
            locked.out.contains(
                "    1. Install git: sudo apt-get update && sudo apt-get install -y git\n"
            ),
            "{}",
            locked.out
        );
    }

    // PDD_SETUP_NO_INSTALL=1 runs no command at all.
    let mut env = m2.env();
    env.insert("PDD_SETUP_NO_INSTALL".to_string(), "1".to_string());
    m2.tool("npm", "#!/bin/sh\nexit 0\n");
    let off_ask = Ask {
        agents: &["codex"],
        ..Default::default()
    };
    let off = run(&m2, &env, off_ask, installs_succeed);
    assert!(off.ran.is_empty(), "{:?}", off.ran);
    assert!(
        off.out.contains(
            "  • Not installing Codex (PDD_SETUP_NO_INSTALL=1). Run: npm i -g @openai/codex\n"
        ),
        "{}",
        off.out
    );
}

#[cfg(target_os = "linux")]
#[test]
fn real_installs_hide_package_manager_output_in_a_log_and_print_its_path_on_failure() {
    let _serial = serial();
    let m = Machine::new();
    std::os::unix::fs::symlink("/bin/sh", m.bin.join("sh")).unwrap();
    std::os::unix::fs::symlink("/usr/bin/env", m.bin.join("env")).unwrap();
    m.tool("node", "#!/bin/sh\necho v22.18.0\n");
    m.tool("gh", "#!/bin/sh\nexit 1\n");
    m.tool("codex", "#!/bin/sh\nexit 0\n");
    m.tool(
        "apt-get",
        "#!/bin/sh\ni=0; while [ $i -lt 40 ]; do echo \"Get:$i http://archive noise\"; i=$((i+1)); done\necho 'E: Unable to locate package' >&2\nexit 100\n",
    );
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let env = m.env();
    let code = run_setup_with_cloud_status(
        &RunSetupOptions {
            package_root: None,
            current_bin: None,
            cwd: &m.cwd,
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
            privilege: Some(Privilege::Root),
            ..Default::default()
        },
        None,
        Cursor::new(Vec::new()),
        &mut stdout,
        &mut stderr,
    );
    let out = String::from_utf8_lossy(&stdout);
    assert_eq!(code, 0, "{out}");
    assert!(
        !out.contains("noise") && !out.contains("Unable to locate"),
        "{out}"
    );
    assert!(
        out.contains("  • Installing git: apt-get update && apt-get install -y git\n"),
        "{out}"
    );
    let line = out
        .lines()
        .find(|l| l.starts_with("  ⚠ Could not install git (log: "))
        .expect(&out);
    let log = line
        .trim_start_matches("  ⚠ Could not install git (log: ")
        .trim_end_matches(").");
    let logged = fs::read_to_string(log).unwrap();
    assert!(logged.contains("Get:39 http://archive noise") && logged.contains("Unable to locate"));
    assert!(
        out.contains("    Run: apt-get update && apt-get install -y git\n"),
        "{out}"
    );
    let _ = fs::remove_file(log);
}

#[cfg(unix)]
#[test]
fn step2_skip_names_request_access_and_mcp_details_mention_claude_only_for_claude() {
    let _serial = serial();
    let m = Machine::new();
    m.ready_prereqs();
    m.tool("gh", "#!/bin/sh\nexit 1\n");
    let decline = Ask {
        yes: false,
        interactive: true,
        replies: "n\nn\n",
        ..Default::default()
    };
    let skipped = run(&m, &m.env(), decline, installs_succeed);
    assert!(skipped.out.contains(
        "  • Skipped. Run `gh auth login`, then `pdd request-access`, to enable Prompt Interpreter access.\n"
    ), "{}", skipped.out);

    let details = |with_claude: bool| {
        let home = m.root.join(format!("mcp-home-{with_claude}"));
        fs::create_dir_all(home.join(".codex")).unwrap();
        fs::write(home.join(".codex/config.toml"), "").unwrap();
        if with_claude {
            fs::write(home.join(".claude.json"), "{}").unwrap();
        }
        let mut env = BTreeMap::new();
        env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
        env.insert("PATH".to_string(), String::new());
        let mut out = Vec::new();
        setup_agent_mcp(
            &SetupMcpOptions {
                env: &env,
                pdd_command: "/opt/pdd".to_string(),
                pdd_args: vec!["mcp".to_string()],
                interactive: true,
                yes: false,
                update_only: false,
            },
            Cursor::new(b"d\nn\n".to_vec()),
            &mut out,
            std::io::sink(),
        );
        String::from_utf8_lossy(&out).into_owned()
    };
    let codex_only = details(false);
    assert!(
        codex_only.contains("Only the PDD server is approved to run on your intent.\n"),
        "{codex_only}"
    );
    assert!(!codex_only.contains("Claude Code keeps"), "{codex_only}");
    assert!(details(true).contains("Claude Code keeps its normal tool approval controls."));
}
