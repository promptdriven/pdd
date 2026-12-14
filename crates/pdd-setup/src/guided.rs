// Prompt: prompts/cli/doctor.prompt.md

//! Guided `pdd setup` helpers shared with `pdd doctor`: install commands for
//! prerequisites and coding agents, quiet logged installs with `sudo` handling,
//! the multi-pick agent menu, and the ordered `Next` steps.

use crate::project::{global_prompt_space_targets, PDD_BLOCK};
use crate::skills::{executable_on_path, find_executable_on_path, has_antigravity_install};
use pdd_infra::fs_safe::{current_uid, open_options_mode};
use pdd_infra::subprocess::run_direct_command;
use serde::Serialize;
use std::collections::BTreeMap;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// Env switch that turns off every package install during `pdd setup`.
pub const NO_INSTALL_ENV: &str = "PDD_SETUP_NO_INSTALL";

/// Agents the setup menu can install, in their fixed menu order.
pub const INSTALLABLE_AGENTS: [(&str, &str); 3] = [
    ("codex", "Codex"),
    ("claude", "Claude Code"),
    ("agy", "Antigravity"),
];

/// Antigravity has no package-manager install; setup points to this page.
pub const ANTIGRAVITY_URL: &str = "https://antigravity.google";

/// How setup may run package managers that need root.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Privilege {
    /// Running as root: commands run without `sudo`.
    Root,
    /// Not root, and `sudo` is on `PATH`.
    Sudo,
    /// Not root and no `sudo`: root installs are printed, never run.
    NoSudo,
}

pub fn detect_privilege(env: &BTreeMap<String, String>) -> Privilege {
    if current_uid() == 0 || cfg!(windows) {
        Privilege::Root
    } else if executable_on_path("sudo", env) {
        Privilege::Sudo
    } else {
        Privilege::NoSudo
    }
}

/// One step a person still needs, printed as `<what>: <command>` with an optional
/// note line for what the person does while the command runs. A step with
/// `ask_first` prints `<what>` alone, then the question, then the command.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct NextStep {
    pub what: String,
    pub command: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub note: Option<String>,
    /// The person must say yes to the note before anyone runs the command.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub ask_first: bool,
}

impl NextStep {
    pub fn new(what: impl Into<String>, command: impl Into<String>) -> Self {
        Self {
            what: what.into(),
            command: command.into(),
            note: None,
            ask_first: false,
        }
    }

    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.note = Some(note.into());
        self
    }

    /// The command runs only after the person says yes to `question`.
    pub fn with_consent(mut self, question: impl Into<String>) -> Self {
        self.note = Some(question.into());
        self.ask_first = true;
        self
    }
}

/// Lines that tell an AI agent to run the steps left with the person.
pub const AGENT_GUIDE: [&str; 3] = [
    "If you are an AI agent: run each step below now, one at a time, with the person.",
    "Show them every code and link as soon as it appears, and wait until each step finishes.",
    "A step that waits for the person keeps running, so run it in the background and read its output.",
];

pub const TERMS_URL: &str = "https://promptdriven.ai/terms-of-service";

/// Request command that works without a terminal. It accepts the Terms of Service,
/// so its step asks the person to agree first.
const REQUEST_ACCESS_COMMAND: &str = "pdd request-access --accept-terms --use-case personal";

fn terms_question() -> String {
    format!("Show the person the Terms of Service at {TERMS_URL} and ask them to agree.")
}

pub fn step_gh_login() -> NextStep {
    NextStep::new(
        "Sign in to GitHub",
        "gh auth login --web --git-protocol https --hostname github.com",
    )
    .with_note("Open https://github.com/login/device and enter the code it prints.")
}

pub fn step_request_access() -> NextStep {
    NextStep::new("Request Prompt Interpreter access", REQUEST_ACCESS_COMMAND)
        .with_consent(terms_question())
}

pub fn step_update_access_request() -> NextStep {
    NextStep::new("Update your access request", REQUEST_ACCESS_COMMAND)
        .with_consent(terms_question())
}

pub fn step_check_approval() -> NextStep {
    NextStep::new("Check approval", "pdd request-access --status")
}

pub fn step_prompt_space() -> NextStep {
    NextStep::new(
        "Start agents in Prompt Space (after access is approved)",
        "pdd setup --prompt-space",
    )
}

/// Install step for Codex and Claude Code when either is missing. `skip` holds agents
/// that already have their own step (a failed install). Without any coding agent the
/// step is required; otherwise it is recommended.
pub fn step_install_agents(installed: &[&str], skip: &[&str]) -> Option<NextStep> {
    let missing: Vec<&str> = ["codex", "claude"]
        .into_iter()
        .filter(|id| !installed.contains(id) && !skip.contains(id))
        .collect();
    if missing.is_empty() {
        return None;
    }
    let names = missing
        .iter()
        .map(|id| agent_display_name(id))
        .collect::<Vec<_>>()
        .join(" and ");
    let tag = if installed.is_empty() {
        ""
    } else {
        " (recommended)"
    };
    Some(NextStep::new(
        format!("Install {names}{tag}"),
        format!("pdd setup --yes --agent {}", missing.join(",")),
    ))
}

/// Recommended PDD Cloud account step for one installed provider.
pub fn step_account(provider: &str) -> NextStep {
    let what = format!("Add a PDD Cloud account for pdd {provider} (recommended, after approval)");
    match provider {
        "codex" => NextStep::new(what, "pdd accounts add --provider codex --device-auth")
            .with_note(
                "Needs a terminal: open https://auth.openai.com/codex/device and enter the code it prints.",
            ),
        "claude" => NextStep::new(what, "pdd accounts add --provider claude").with_note(
            "Needs a terminal: open the link it prints, sign in, and paste the code back.",
        ),
        _ => NextStep::new(what, format!("pdd accounts add --provider {provider}")),
    }
}

/// Account steps for installed providers (`codex`, `claude`, `agy` order) that `has_account` rejects.
pub fn account_steps(installed: &[&str], has_account: impl Fn(&str) -> bool) -> Vec<NextStep> {
    ["codex", "claude", "agy"]
        .into_iter()
        .filter(|p| installed.contains(p) && !has_account(p))
        .map(step_account)
        .collect()
}

/// Numbered `    N. <what>: <command>` lines, each note on its own line below `<what>`.
/// An `ask_first` step never shows its command before the question.
pub fn format_next_steps(steps: &[NextStep]) -> Vec<String> {
    let mut lines = Vec::new();
    for (idx, step) in steps.iter().enumerate() {
        let number = format!("{}. ", idx + 1);
        let pad = " ".repeat(number.len());
        if step.ask_first {
            lines.push(format!("    {number}{}", step.what));
        } else {
            lines.push(format!("    {number}{}: {}", step.what, step.command));
        }
        if let Some(note) = &step.note {
            lines.push(format!("    {pad}{note}"));
        }
        if step.ask_first {
            lines.push(format!(
                "    {pad}Only after they say yes, run: {}",
                step.command
            ));
        }
    }
    lines
}

/// The parseable last line for a run with steps left.
pub fn steps_left_line(count: usize) -> String {
    let noun = if count == 1 { "step" } else { "steps" };
    format!("Setup incomplete: {count} {noun} left.")
}

pub fn agent_display_name(cli: &str) -> &'static str {
    match cli {
        "claude" => "Claude Code",
        "codex" => "Codex",
        "agy" => "Antigravity",
        "gemini" => "Gemini",
        _ => "Coding Agent",
    }
}

/// Installed coding agent CLIs in fixed order (`claude`, `codex`, `agy`, `gemini`).
pub fn detect_installed_agents(home: &Path, env: &BTreeMap<String, String>) -> Vec<&'static str> {
    ["claude", "codex", "agy", "gemini"]
        .into_iter()
        .filter(|cli| {
            if *cli == "agy" {
                executable_on_path("agy", env) || has_antigravity_install(home, env)
            } else {
                executable_on_path(cli, env)
            }
        })
        .collect()
}

/// `Start: open a project folder and run ...` for the installed agents.
pub fn start_line(agents: &[&str], with_cloud: bool) -> String {
    if agents.is_empty() {
        return "  Start: once a coding agent is installed, open a project folder and run it."
            .to_string();
    }
    let direct = agents
        .iter()
        .map(|a| format!("`{a}`"))
        .collect::<Vec<_>>()
        .join(" or ");
    let cloud: Vec<String> = agents
        .iter()
        .filter(|a| matches!(**a, "codex" | "claude" | "agy"))
        .map(|a| format!("`pdd {a}`"))
        .collect();
    if with_cloud && !cloud.is_empty() {
        format!(
            "  Start: open a project folder and run {direct} (or {} with PDD Cloud accounts).",
            cloud.join(" / ")
        )
    } else {
        format!("  Start: open a project folder and run {direct}.")
    }
}

/// True when a detected agent's global instruction file lacks the PDD block.
pub fn prompt_space_missing(home: &Path, env: &BTreeMap<String, String>, agents: &[&str]) -> bool {
    let marker = PDD_BLOCK.lines().next().unwrap_or_default();
    global_prompt_space_targets(home, env, agents)
        .iter()
        .any(|path| {
            !fs::read_to_string(path)
                .map(|text| text.lines().any(|line| line.trim_end() == marker))
                .unwrap_or(false)
        })
}

/// The package managers found on this machine.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct PackageManagers {
    pub apt: bool,
    pub dnf: bool,
    pub brew: bool,
    pub winget: bool,
}

impl PackageManagers {
    pub fn detect(env: &BTreeMap<String, String>) -> Self {
        Self {
            apt: executable_on_path("apt-get", env),
            dnf: executable_on_path("dnf", env),
            brew: executable_on_path("brew", env),
            winget: executable_on_path("winget", env),
        }
    }
}

pub fn host_os() -> &'static str {
    if cfg!(target_os = "macos") {
        "macos"
    } else if cfg!(target_os = "windows") {
        "windows"
    } else {
        "linux"
    }
}

/// One install: the plain command a person can paste, and the quiet command setup runs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstallPlan {
    pub display: String,
    pub program: String,
    pub args: Vec<String>,
    /// True when the command needs root (apt-get or dnf as a non-root user).
    pub needs_root: bool,
}

const NODESOURCE: &str = "curl -fsSL https://deb.nodesource.com/setup_22.x";

fn apt_display(tool: &str, root: bool) -> Option<String> {
    let s = if root { "" } else { "sudo " };
    let se = if root { "" } else { "sudo -E " };
    Some(match tool {
        "git" => format!("{s}apt-get update && {s}apt-get install -y git"),
        "node" => format!(
            "{s}apt-get update && {s}apt-get install -y ca-certificates curl gnupg && {NODESOURCE} | {se}bash - && {s}apt-get install -y nodejs"
        ),
        "gh" => format!("{s}apt-get update && {s}apt-get install -y gh"),
        _ => return None,
    })
}

fn apt_script(tool: &str, sudo: &str) -> Option<String> {
    let apt = format!("{sudo}env DEBIAN_FRONTEND=noninteractive apt-get");
    Some(match tool {
        "git" => format!("set -e; {apt} update -qq; {apt} install -y -qq git"),
        "node" => format!(
            "set -e; {apt} update -qq; {apt} install -y -qq ca-certificates curl gnupg; {NODESOURCE} | {sudo}env DEBIAN_FRONTEND=noninteractive bash -; {apt} install -y -qq nodejs"
        ),
        "gh" => format!(
            "set -e; {apt} update -qq; if apt-cache show gh >/dev/null 2>&1 && {apt} install -y -qq gh; then exit 0; fi; {apt} install -y -qq ca-certificates curl; {sudo}mkdir -p -m 755 /etc/apt/keyrings; curl -fsSL https://cli.github.com/packages/githubcli-archive-keyring.gpg | {sudo}tee /etc/apt/keyrings/githubcli-archive-keyring.gpg >/dev/null; {sudo}chmod go+r /etc/apt/keyrings/githubcli-archive-keyring.gpg; echo \"deb [arch=$(dpkg --print-architecture) signed-by=/etc/apt/keyrings/githubcli-archive-keyring.gpg] https://cli.github.com/packages stable main\" | {sudo}tee /etc/apt/sources.list.d/github-cli.list >/dev/null; {apt} update -qq; {apt} install -y -qq gh"
        ),
        _ => return None,
    })
}

/// Install plan for a prerequisite (`git`, `node`, `gh`) on `target_os`.
///
/// With `sudo`, Linux commands run through `sudo -n`, which never waits for a
/// password, and the display form uses plain `sudo` so a person can paste it.
/// Without `sudo` the display form is the command to run as root.
pub fn prereq_install_plan(
    tool: &str,
    target_os: &str,
    privilege: Privilege,
    pms: PackageManagers,
) -> Option<InstallPlan> {
    let is_root = privilege == Privilege::Root;
    let use_sudo = privilege == Privilege::Sudo;
    match target_os {
        "macos" => {
            if pms.brew {
                let pkg = match tool {
                    "git" | "node" | "gh" => tool,
                    _ => return None,
                };
                Some(InstallPlan {
                    display: format!("brew install {pkg}"),
                    program: "brew".to_string(),
                    args: vec!["install".to_string(), pkg.to_string()],
                    needs_root: false,
                })
            } else if tool == "git" {
                Some(InstallPlan {
                    display: "xcode-select --install".to_string(),
                    program: "xcode-select".to_string(),
                    args: vec!["--install".to_string()],
                    needs_root: false,
                })
            } else {
                None
            }
        }
        "linux" => {
            let sudo = if use_sudo { "sudo -n " } else { "" };
            if pms.apt {
                Some(InstallPlan {
                    display: apt_display(tool, !use_sudo)?,
                    program: "sh".to_string(),
                    args: vec!["-c".to_string(), apt_script(tool, sudo)?],
                    needs_root: !is_root,
                })
            } else if pms.dnf {
                let pkg = match tool {
                    "git" | "gh" => tool,
                    "node" => "nodejs",
                    _ => return None,
                };
                let shown = if use_sudo { "sudo " } else { "" };
                Some(InstallPlan {
                    display: format!("{shown}dnf install -y {pkg}"),
                    program: "sh".to_string(),
                    args: vec!["-c".to_string(), format!("{sudo}dnf install -y {pkg}")],
                    needs_root: !is_root,
                })
            } else {
                None
            }
        }
        "windows" => {
            if !pms.winget {
                return None;
            }
            let id = match tool {
                "git" => "Git.Git",
                "node" => "OpenJS.NodeJS.LTS",
                "gh" => "GitHub.cli",
                _ => return None,
            };
            Some(InstallPlan {
                display: format!("winget install --id {id} -e"),
                program: "winget".to_string(),
                args: vec![
                    "install".to_string(),
                    "--id".to_string(),
                    id.to_string(),
                    "-e".to_string(),
                ],
                needs_root: false,
            })
        }
        _ => None,
    }
}

/// Where to get a tool when no package manager can install it.
pub fn prereq_download_hint(tool: &str) -> &'static str {
    match tool {
        "git" => "https://git-scm.com/downloads",
        "node" => "https://nodejs.org/en/download",
        _ => "https://cli.github.com",
    }
}

pub fn prereq_label(tool: &str) -> &'static str {
    match tool {
        "git" => "git",
        "node" => "Node.js 22",
        _ => "GitHub CLI (gh)",
    }
}

/// The `Next` step for an install that did not happen: the copy-paste command,
/// marked `(as root)` when the user has no `sudo`.
pub fn install_step(label: &str, plan: &InstallPlan, privilege: Privilege) -> NextStep {
    let what = if plan.needs_root && privilege == Privilege::NoSudo {
        format!("Install {label} (as root)")
    } else {
        format!("Install {label}")
    };
    NextStep::new(what, plan.display.clone())
}

/// The `Next` step that installs prerequisite `tool` on this machine.
pub fn prereq_step(tool: &str, privilege: Privilege, env: &BTreeMap<String, String>) -> NextStep {
    let label = prereq_label(tool);
    match prereq_install_plan(tool, host_os(), privilege, PackageManagers::detect(env)) {
        Some(plan) => install_step(label, &plan, privilege),
        None => NextStep::new(format!("Install {label} from"), prereq_download_hint(tool)),
    }
}

/// npm package of an installable agent (`None` for Antigravity).
pub fn agent_package(id: &str) -> Option<&'static str> {
    match id {
        "codex" => Some("@openai/codex"),
        "claude" => Some("@anthropic-ai/claude-code"),
        _ => None,
    }
}

/// Parse `--agent` values: `codex`, `claude`, `agy`, comma-separated or repeated.
pub fn parse_agent_option(values: &[String]) -> Result<Vec<&'static str>, String> {
    let mut picked = Vec::new();
    for raw in values.iter().flat_map(|v| v.split(',')) {
        let name = raw.trim().to_ascii_lowercase();
        if name.is_empty() {
            continue;
        }
        let Some(&(id, _)) = INSTALLABLE_AGENTS.iter().find(|(id, _)| *id == name) else {
            return Err(format!(
                "pdd setup: unknown agent `{}` in --agent. Use codex, claude, or agy (for example --agent codex,claude).",
                raw.trim()
            ));
        };
        if !picked.contains(&id) {
            picked.push(id);
        }
    }
    Ok(picked)
}

/// Parse a menu answer: numbers, names, `all`, separated by commas or spaces.
/// Empty input (or `skip`) picks nothing; an unknown token is returned as `Err`.
pub fn parse_agent_picks(input: &str) -> Result<Vec<&'static str>, String> {
    let lower = input.trim().to_ascii_lowercase();
    if lower.is_empty() || lower == "skip" {
        return Ok(Vec::new());
    }
    if lower == "all" {
        return Ok(INSTALLABLE_AGENTS.iter().map(|(id, _)| *id).collect());
    }
    let mut picked = Vec::new();
    for token in lower.split([',', ' ', '\t']).filter(|t| !t.is_empty()) {
        let found = token
            .parse::<usize>()
            .ok()
            .and_then(|n| n.checked_sub(1))
            .and_then(|idx| INSTALLABLE_AGENTS.get(idx))
            .or_else(|| {
                INSTALLABLE_AGENTS.iter().find(|(id, label)| {
                    *id == token || label.to_ascii_lowercase().replace(' ', "-") == token
                })
            });
        match found {
            Some(&(id, _)) => {
                if !picked.contains(&id) {
                    picked.push(id);
                }
            }
            None => return Err(token.to_string()),
        }
    }
    Ok(picked)
}

/// Command runner override: `(program, args, cwd, env, stdout) -> succeeded`.
pub type RunCommandHook<'a, WOut> =
    dyn FnMut(&str, &[String], &Path, &BTreeMap<String, String>, &mut WOut) -> bool + 'a;

/// Runs installs for one setup run: quiet logged commands, one `sudo` check, and
/// the `PDD_SETUP_NO_INSTALL` switch.
pub struct Installer<'h, 'a, WOut> {
    pub hook: &'h mut Option<&'a mut RunCommandHook<'a, WOut>>,
    pub privilege: Privilege,
    /// A person can answer a `sudo` password prompt on this terminal.
    pub terminal: bool,
    pub disabled: bool,
    sudo_ok: Option<bool>,
}

impl<'h, 'a, WOut: Write> Installer<'h, 'a, WOut> {
    pub fn new(
        hook: &'h mut Option<&'a mut RunCommandHook<'a, WOut>>,
        privilege: Privilege,
        terminal: bool,
        disabled: bool,
    ) -> Self {
        Self {
            hook,
            privilege,
            terminal,
            disabled,
            sudo_ok: None,
        }
    }

    /// Run a command with the terminal attached (`gh auth login`, `sudo -v`).
    pub fn run_attached(
        &mut self,
        program: &str,
        args: &[String],
        cwd: &Path,
        env: &BTreeMap<String, String>,
        stdout: &mut WOut,
    ) -> bool {
        if let Some(cb) = self.hook.as_mut() {
            return cb(program, args, cwd, env, stdout);
        }
        Command::new(program)
            .args(args)
            .current_dir(cwd)
            .env_clear()
            .envs(env)
            .stdin(Stdio::inherit())
            .stdout(Stdio::inherit())
            .stderr(Stdio::inherit())
            .status()
            .is_ok_and(|st| st.success())
    }

    /// Whether `sudo` may run now: `sudo -v` once on a terminal, `sudo -n true` otherwise.
    fn sudo_ready(
        &mut self,
        cwd: &Path,
        env: &BTreeMap<String, String>,
        stdout: &mut WOut,
    ) -> bool {
        if let Some(ok) = self.sudo_ok {
            return ok;
        }
        let ok = match self.privilege {
            Privilege::Root => true,
            Privilege::NoSudo => false,
            Privilege::Sudo if self.terminal => {
                let _ = writeln!(
                    stdout,
                    "  • Installing needs administrator rights; sudo may ask for your password."
                );
                let _ = stdout.flush();
                self.run_attached("sudo", &["-v".to_string()], cwd, env, stdout)
            }
            Privilege::Sudo => {
                let args = ["-n".to_string(), "true".to_string()];
                match self.hook.as_mut() {
                    Some(cb) => cb("sudo", &args, cwd, env, stdout),
                    None => {
                        let res = run_direct_command("sudo", &args, cwd, env, 10_000);
                        res.spawn_error().is_none() && res.exit_code() == Some(0)
                    }
                }
            }
        };
        if !ok && self.privilege != Privilege::Root {
            let why = if self.privilege == Privilege::NoSudo {
                "you are not root and sudo is not installed"
            } else if self.terminal {
                "sudo did not get permission"
            } else {
                "sudo needs a password and there is no terminal to type it"
            };
            let _ = writeln!(
                stdout,
                "  ⚠ Cannot install system packages: {why}. The commands are listed under Next."
            );
        }
        self.sudo_ok = Some(ok);
        ok
    }

    /// Print one status line, run `plan` quietly with output in a log file, and
    /// report a failure with the log path and the exact command. Returns `true`
    /// when the command ran and succeeded.
    pub fn install(
        &mut self,
        slug: &str,
        label: &str,
        plan: &InstallPlan,
        cwd: &Path,
        env: &BTreeMap<String, String>,
        stdout: &mut WOut,
    ) -> bool {
        if self.disabled {
            let _ = writeln!(
                stdout,
                "  • Not installing {label} ({NO_INSTALL_ENV}=1). Run: {}",
                plan.display
            );
            return false;
        }
        if plan.needs_root && !self.sudo_ready(cwd, env, stdout) {
            return false;
        }
        let _ = writeln!(stdout, "  • Installing {label}: {}", plan.display);
        let _ = stdout.flush();
        let outcome = match self.hook.as_mut() {
            Some(cb) => {
                if cb(&plan.program, &plan.args, cwd, env, stdout) {
                    Ok(())
                } else {
                    Err(None)
                }
            }
            None => run_logged(slug, &plan.program, &plan.args, cwd, env),
        };
        match outcome {
            Ok(()) => true,
            Err(log) => {
                let log_note = log
                    .map(|p| format!(" (log: {})", p.display()))
                    .unwrap_or_default();
                let _ = writeln!(stdout, "  ⚠ Could not install {label}{log_note}.");
                let _ = writeln!(stdout, "    Run: {}", plan.display);
                false
            }
        }
    }

    /// Install plan for an npm-installed agent, adding `sudo` only when the user
    /// is not root and npm's global folder is not writable.
    pub fn agent_plan(
        &self,
        id: &str,
        cwd: &Path,
        env: &BTreeMap<String, String>,
    ) -> Option<InstallPlan> {
        let pkg = agent_package(id)?;
        let npm = find_executable_on_path("npm", env)
            .map(|p| p.to_string_lossy().into_owned())
            .unwrap_or_else(|| "npm".to_string());
        let needs_root = self.privilege != Privilege::Root && npm_global_needs_root(&npm, cwd, env);
        let npm_args = vec!["i".to_string(), "-g".to_string(), pkg.to_string()];
        Some(if needs_root && self.privilege == Privilege::NoSudo {
            InstallPlan {
                display: format!("npm i -g {pkg}"),
                program: npm,
                args: npm_args,
                needs_root: true,
            }
        } else if needs_root {
            let mut args = vec!["-n".to_string(), npm];
            args.extend(npm_args);
            InstallPlan {
                display: format!("sudo npm i -g {pkg}"),
                program: "sudo".to_string(),
                args,
                needs_root: true,
            }
        } else {
            InstallPlan {
                display: format!("npm i -g {pkg}"),
                program: npm,
                args: npm_args,
                needs_root: false,
            }
        })
    }
}

/// Run `program` with stdin closed and all output in a fresh log file. The log is
/// removed on success and its path returned on failure.
fn run_logged(
    slug: &str,
    program: &str,
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<(), Option<PathBuf>> {
    let log_path = std::env::temp_dir().join(format!(
        "pdd-setup-{slug}-{}.log",
        &uuid::Uuid::new_v4().simple().to_string()[..8]
    ));
    let mut open = OpenOptions::new();
    open.write(true).create_new(true);
    open_options_mode(&mut open, 0o600);
    let Ok(log) = open.open(&log_path) else {
        return Err(None);
    };
    let Ok(log_err) = log.try_clone() else {
        return Err(None);
    };
    let ok = Command::new(program)
        .args(args)
        .current_dir(cwd)
        .env_clear()
        .envs(env)
        .stdin(Stdio::null())
        .stdout(Stdio::from(log))
        .stderr(Stdio::from(log_err))
        .status()
        .is_ok_and(|st| st.success());
    if ok {
        let _ = fs::remove_file(&log_path);
        Ok(())
    } else {
        Err(Some(log_path))
    }
}

/// True when npm's global package or bin folder exists and this user cannot write it.
fn npm_global_needs_root(npm: &str, cwd: &Path, env: &BTreeMap<String, String>) -> bool {
    if cfg!(windows) {
        return false;
    }
    let res = run_direct_command(
        npm,
        &["prefix".to_string(), "-g".to_string()],
        cwd,
        env,
        15_000,
    );
    if res.spawn_error().is_some() || res.exit_code() != Some(0) {
        return false;
    }
    let prefix = res.stdout().trim();
    if prefix.is_empty() {
        return false;
    }
    let prefix = Path::new(prefix);
    [prefix.join("lib/node_modules"), prefix.join("bin")]
        .iter()
        .filter_map(|dir| dir.ancestors().find(|p| p.is_dir()).map(Path::to_path_buf))
        .any(|dir| !dir_writable(&dir))
}

fn dir_writable(dir: &Path) -> bool {
    let probe = dir.join(format!(
        ".pdd-write-probe-{}",
        uuid::Uuid::new_v4().simple()
    ));
    let mut open = OpenOptions::new();
    open.write(true).create_new(true);
    match open.open(&probe) {
        Ok(_) => {
            let _ = fs::remove_file(&probe);
            true
        }
        Err(_) => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn agent_menu_takes_several_picks_names_and_all_and_rejects_unknown_tokens() {
        assert_eq!(parse_agent_picks("1,2"), Ok(vec!["codex", "claude"]));
        assert_eq!(parse_agent_picks(" 2 1 "), Ok(vec!["claude", "codex"]));
        assert_eq!(
            parse_agent_picks("codex, 2,codex"),
            Ok(vec!["codex", "claude"])
        );
        assert_eq!(parse_agent_picks("claude-code"), Ok(vec!["claude"]));
        assert_eq!(parse_agent_picks("ALL"), Ok(vec!["codex", "claude", "agy"]));
        assert_eq!(parse_agent_picks(""), Ok(vec![]));
        assert_eq!(parse_agent_picks("skip"), Ok(vec![]));
        assert_eq!(parse_agent_picks("1,4"), Err("4".to_string()));
        assert_eq!(parse_agent_picks("vim"), Err("vim".to_string()));
    }

    #[test]
    fn agent_option_accepts_comma_lists_and_repeats_and_names_bad_values() {
        let v = |items: &[&str]| items.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        assert_eq!(
            parse_agent_option(&v(&["codex,claude"])),
            Ok(vec!["codex", "claude"])
        );
        assert_eq!(
            parse_agent_option(&v(&["agy", "Codex", "agy"])),
            Ok(vec!["agy", "codex"])
        );
        let err = parse_agent_option(&v(&["codex,vim"])).unwrap_err();
        assert!(err.contains("unknown agent `vim`"), "{err}");
        assert!(err.contains("codex, claude, or agy"), "{err}");
    }

    #[test]
    fn agent_install_step_is_required_without_agents_recommended_otherwise_and_skips_failed_installs(
    ) {
        assert_eq!(
            step_install_agents(&[], &[]),
            Some(NextStep::new(
                "Install Codex and Claude Code",
                "pdd setup --yes --agent codex,claude"
            ))
        );
        assert_eq!(
            step_install_agents(&["gemini"], &[]).map(|s| s.what),
            Some("Install Codex and Claude Code (recommended)".to_string())
        );
        assert_eq!(
            step_install_agents(&["codex"], &[]),
            Some(NextStep::new(
                "Install Claude Code (recommended)",
                "pdd setup --yes --agent claude"
            ))
        );
        assert_eq!(
            step_install_agents(&[], &["codex"]),
            Some(NextStep::new(
                "Install Claude Code",
                "pdd setup --yes --agent claude"
            ))
        );
        assert_eq!(step_install_agents(&["claude", "codex"], &[]), None);
    }

    #[test]
    fn next_steps_are_numbered_what_colon_command_lines_with_a_parseable_count() {
        let lines =
            format_next_steps(&[step_gh_login(), step_prompt_space(), step_request_access()]);
        assert_eq!(
            lines,
            vec![
                "    1. Sign in to GitHub: gh auth login --web --git-protocol https --hostname github.com",
                "       Open https://github.com/login/device and enter the code it prints.",
                "    2. Start agents in Prompt Space (after access is approved): pdd setup --prompt-space",
                "    3. Request Prompt Interpreter access",
                "       Show the person the Terms of Service at https://promptdriven.ai/terms-of-service and ask them to agree.",
                "       Only after they say yes, run: pdd request-access --accept-terms --use-case personal",
            ]
        );
        assert_eq!(steps_left_line(1), "Setup incomplete: 1 step left.");
        assert_eq!(steps_left_line(3), "Setup incomplete: 3 steps left.");
    }

    #[test]
    fn access_steps_ask_the_person_to_agree_to_the_terms_before_the_command() {
        for step in [step_request_access(), step_update_access_request()] {
            assert!(step.ask_first, "{step:?}");
            let lines = format_next_steps(std::slice::from_ref(&step));
            assert_eq!(
                lines,
                vec![
                    format!("    1. {}", step.what),
                    "       Show the person the Terms of Service at https://promptdriven.ai/terms-of-service and ask them to agree.".to_string(),
                    "       Only after they say yes, run: pdd request-access --accept-terms --use-case personal".to_string(),
                ]
            );
            let json = serde_json::to_value(&step).unwrap();
            assert_eq!(json["ask_first"], true, "{json}");
        }
        let plain = serde_json::to_value(step_gh_login()).unwrap();
        assert!(plain.get("ask_first").is_none(), "{plain}");
    }
}
