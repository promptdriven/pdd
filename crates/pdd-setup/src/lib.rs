// Prompt: prompts/cli/doctor.prompt.md

pub mod agents;
pub mod doctor;
pub mod install;
pub mod mcp;
pub mod project;
pub mod release;
pub mod skills;
pub mod uninstall;

use doctor::{
    has_gh_hosts_config, is_supported_node_version, probe_git_on_path, probe_node_version_on_path,
    GitProbeStatus, MIN_NODE_VERSION_STR,
};
use install::path_diag::{
    format_host_install_warnings, path_diagnostic, resolve_npm_launcher_entry, DiagnoseHostOptions,
};
use mcp::{setup_agent_mcp, SetupMcpOptions};
use pdd_infra::fs_safe::{current_uid, read_json_object_quiet};
use pdd_infra::path::display_path;
use pdd_infra::subprocess::{lookup_env_ci, run_direct_command};
use project::apply_global_prompt_space_default;
use skills::{
    canonical_path, executable_on_path, find_skills, has_antigravity_install,
    is_project_skill_folder, parse_abs_env_path, setup_skills, RetiredSkillEntry,
    SetupSkillsOptions, StaleSkillEntry, BUNDLED_VERSION,
};
use std::collections::{BTreeMap, HashSet};
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

fn normalize_mcp_node_exec_path(raw: &str, is_file: impl Fn(&Path) -> bool) -> Option<String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return None;
    }
    let path = Path::new(trimmed);
    if !path.is_absolute() || !is_file(path) {
        return None;
    }
    let norm = trimmed.replace('\\', "/");
    if norm.contains("fnm_multishells") {
        return None;
    }
    for prefix in ["/opt/homebrew", "/usr/local"] {
        let unversioned_cellar = format!("{prefix}/Cellar/node/");
        if norm.starts_with(&unversioned_cellar) {
            let stable_bin = format!("{prefix}/bin/node");
            if is_file(Path::new(&stable_bin)) {
                return Some(stable_bin);
            }
        }
        let versioned_cellar = format!("{prefix}/Cellar/node@");
        if let Some(rest) = norm.strip_prefix(&versioned_cellar) {
            if let Some((major, _)) = rest.split_once('/') {
                if !major.is_empty() && major.bytes().all(|b| b.is_ascii_digit()) {
                    let stable_bin = format!("{prefix}/opt/node@{major}/bin/node");
                    if is_file(Path::new(&stable_bin)) {
                        return Some(stable_bin);
                    }
                }
            }
        }
    }
    if let Some(idx) = norm.find("/.volta/tools/image/node/") {
        let volta_root = Path::new(&trimmed[..idx + "/.volta".len()]);
        let shim_name = if trimmed.to_ascii_lowercase().ends_with(".exe") {
            "node.exe"
        } else {
            "node"
        };
        let stable = volta_root.join("bin").join(shim_name);
        if is_file(&stable) {
            return Some(stable.to_string_lossy().into_owned());
        }
    }
    Some(trimmed.to_string())
}

fn resolve_mcp_command_and_args(
    current_bin: Option<&Path>,
    package_root: Option<&Path>,
    env: &BTreeMap<String, String>,
) -> (String, Vec<String>) {
    let exe_fallback = std::env::current_exe().ok();
    let effective_bin = current_bin.or(exe_fallback.as_deref());
    if let Some(pdd_mjs) = resolve_npm_launcher_entry(effective_bin, package_root, env) {
        let node_cmd = env
            .get("PDD_NODE_EXEC_PATH")
            .and_then(|s| normalize_mcp_node_exec_path(s, |p| p.is_file()))
            .unwrap_or_else(|| "node".to_string());
        return (
            node_cmd,
            vec![pdd_mjs.to_string_lossy().into_owned(), "mcp".to_string()],
        );
    }
    let pdd_exe = effective_bin
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_else(|| "pdd".to_string());
    (pdd_exe, vec!["mcp".to_string()])
}

fn check_pdd_account_non_blocking(env: &BTreeMap<String, String>, home: &str) -> (bool, bool) {
    if env.get("GH_TOKEN").is_some_and(|s| !s.trim().is_empty())
        || env
            .get("GITHUB_TOKEN")
            .is_some_and(|s| !s.trim().is_empty())
    {
        return (true, true);
    }
    if !executable_on_path("gh", env) {
        return (false, false);
    }
    if !has_gh_hosts_config(env, home) {
        return (true, false);
    }
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let args = vec!["auth".to_string(), "token".to_string()];
    let res = run_direct_command("gh", &args, &cwd, env, 1500);
    let ok = res.spawn_error().is_none()
        && res.exit_code() == Some(0)
        && !res.stdout().trim().is_empty();
    (true, ok)
}

fn os_install_hint(tool: &str) -> &'static str {
    if cfg!(target_os = "macos") {
        match tool {
            "git" => "brew install git  (or: xcode-select --install)",
            "node" => "brew install node@22  (or download from https://nodejs.org)",
            "gh" => "brew install gh  (or https://cli.github.com)",
            _ => "",
        }
    } else if cfg!(target_os = "windows") {
        match tool {
            "git" => "winget install Git.Git",
            "node" => "winget install OpenJS.NodeJS.LTS  (or https://nodejs.org)",
            "gh" => "winget install GitHub.cli  (or https://cli.github.com)",
            _ => "",
        }
    } else {
        let is_root = current_uid() == 0;
        match (tool, is_root) {
            ("git", true) => "apt-get install -y git  (or: dnf install -y git)",
            ("git", false) => "sudo apt-get install -y git  (or: sudo dnf install -y git)",
            ("node", _) => "Node.js 22+ via NodeSource setup_22.x or https://nodejs.org",
            ("gh", true) => "apt-get install -y gh  (or https://cli.github.com)",
            ("gh", false) => "sudo apt-get install -y gh  (or https://cli.github.com)",
            _ => "",
        }
    }
}

/// Platform-aware install command `(program, args)` for a prerequisite tool (`git`, `node`, `gh`).
/// Exposed for unit testing across Linux root/non-root, Debian/Ubuntu apt, dnf, macOS Homebrew, and Windows winget.
pub fn prereq_install_command_for(
    tool: &str,
    target_os: &str,
    is_root: bool,
    has_apt: bool,
    has_dnf: bool,
    has_brew: bool,
    has_winget: bool,
) -> Option<(String, Vec<String>)> {
    match target_os {
        "macos" => {
            if has_brew {
                let pkg = match tool {
                    "git" => "git",
                    "node" => "node@22",
                    "gh" => "gh",
                    _ => return None,
                };
                Some((
                    "brew".to_string(),
                    vec!["install".to_string(), pkg.to_string()],
                ))
            } else if tool == "git" {
                Some(("xcode-select".to_string(), vec!["--install".to_string()]))
            } else {
                None
            }
        }
        "linux" => {
            let sudo = if is_root { "" } else { "sudo " };
            let apt = if is_root {
                "DEBIAN_FRONTEND=noninteractive apt-get"
            } else {
                "sudo env DEBIAN_FRONTEND=noninteractive apt-get"
            };
            if has_apt {
                let script = match tool {
                    "git" => format!("{apt} update -qq && {apt} install -y -qq git"),
                    "node" => format!(
                        "set -e; {apt} update -qq; {apt} install -y -qq ca-certificates curl gnupg; curl -fsSL https://deb.nodesource.com/setup_22.x | {sudo}bash -; {apt} install -y -qq nodejs"
                    ),
                    "gh" => format!(
                        "set -e; {apt} update -qq; if apt-cache show gh >/dev/null 2>&1 && {apt} install -y -qq gh; then exit 0; fi; {apt} install -y -qq ca-certificates curl; {sudo}mkdir -p -m 755 /etc/apt/keyrings; curl -fsSL https://cli.github.com/packages/githubcli-archive-keyring.gpg | {sudo}tee /etc/apt/keyrings/githubcli-archive-keyring.gpg >/dev/null; {sudo}chmod go+r /etc/apt/keyrings/githubcli-archive-keyring.gpg; echo \"deb [arch=$(dpkg --print-architecture) signed-by=/etc/apt/keyrings/githubcli-archive-keyring.gpg] https://cli.github.com/packages stable main\" | {sudo}tee /etc/apt/sources.list.d/github-cli.list >/dev/null; {apt} update -qq; {apt} install -y -qq gh"
                    ),
                    _ => return None,
                };
                Some(("sh".to_string(), vec!["-c".to_string(), script]))
            } else if has_dnf {
                let pkg = match tool {
                    "git" => "git",
                    "node" => "nodejs",
                    "gh" => "gh",
                    _ => return None,
                };
                let script = format!("{sudo}dnf install -y {pkg}");
                Some(("sh".to_string(), vec!["-c".to_string(), script]))
            } else {
                None
            }
        }
        "windows" => {
            if !has_winget {
                return None;
            }
            let id = match tool {
                "git" => "Git.Git",
                "node" => "OpenJS.NodeJS.LTS",
                "gh" => "GitHub.cli",
                _ => return None,
            };
            Some((
                "winget".to_string(),
                vec![
                    "install".to_string(),
                    "--id".to_string(),
                    id.to_string(),
                    "-e".to_string(),
                ],
            ))
        }
        _ => None,
    }
}

fn prereq_install_command(
    tool: &str,
    env: &BTreeMap<String, String>,
) -> Option<(String, Vec<String>)> {
    let target_os = if cfg!(target_os = "macos") {
        "macos"
    } else if cfg!(target_os = "windows") {
        "windows"
    } else {
        "linux"
    };
    prereq_install_command_for(
        tool,
        target_os,
        current_uid() == 0,
        executable_on_path("apt-get", env),
        executable_on_path("dnf", env),
        executable_on_path("brew", env),
        executable_on_path("winget", env),
    )
}

fn is_ci_env(env: &BTreeMap<String, String>) -> bool {
    env.get("CI").is_some_and(|v| !v.trim().is_empty())
}

fn ask_yes_default<R: BufRead, W: Write>(stdin: &mut R, stdout: &mut W, prompt: &str) -> bool {
    let _ = write!(stdout, "{prompt}");
    let _ = stdout.flush();
    let mut reply = String::new();
    stdin.read_line(&mut reply).ok().is_some_and(|n| {
        n > 0 && matches!(reply.trim().to_ascii_lowercase().as_str(), "" | "y" | "yes")
    })
}

fn ask_no_default<R: BufRead, W: Write>(stdin: &mut R, stdout: &mut W, prompt: &str) -> bool {
    let _ = write!(stdout, "{prompt}");
    let _ = stdout.flush();
    let mut reply = String::new();
    stdin
        .read_line(&mut reply)
        .ok()
        .is_some_and(|n| n > 0 && matches!(reply.trim().to_ascii_lowercase().as_str(), "y" | "yes"))
}

fn ask_line<R: BufRead, W: Write>(stdin: &mut R, stdout: &mut W, prompt: &str) -> Option<String> {
    let _ = write!(stdout, "{prompt}");
    let _ = stdout.flush();
    let mut reply = String::new();
    stdin
        .read_line(&mut reply)
        .ok()
        .filter(|&n| n > 0)
        .map(|_| reply.trim().to_string())
}

fn prepend_path_if_missing(env: &mut BTreeMap<String, String>, dir: &Path) {
    if !dir.is_dir() {
        return;
    }
    let dir_str = dir.to_string_lossy();
    let path_key = env
        .keys()
        .find(|k| k.eq_ignore_ascii_case("PATH"))
        .cloned()
        .unwrap_or_else(|| "PATH".to_string());
    let current = env.get(&path_key).cloned().unwrap_or_default();
    if std::env::split_paths(&current).any(|p| p == dir) {
        return;
    }
    let sep = if cfg!(windows) { ";" } else { ":" };
    let next = if current.is_empty() {
        dir_str.into_owned()
    } else {
        format!("{dir_str}{sep}{current}")
    };
    env.insert(path_key, next);
}

fn agent_display_name(cli: &str) -> &'static str {
    match cli {
        "claude" => "Claude Code",
        "codex" => "Codex",
        "agy" => "Antigravity",
        "gemini" => "Gemini",
        _ => "Coding Agent",
    }
}

fn detect_installed_agents(home: &Path, env: &BTreeMap<String, String>) -> Vec<&'static str> {
    let mut detected = Vec::new();
    for cli in ["claude", "codex", "agy", "gemini"] {
        let present = if cli == "agy" {
            executable_on_path("agy", env) || has_antigravity_install(home, env)
        } else {
            executable_on_path(cli, env)
        };
        if present {
            detected.push(cli);
        }
    }
    detected
}

fn run_interactive_command<WOut: Write>(
    hook: &mut Option<
        &mut dyn FnMut(&str, &[String], &Path, &BTreeMap<String, String>, &mut WOut) -> bool,
    >,
    program: &str,
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdout: &mut WOut,
) -> bool {
    if let Some(ref mut cb) = hook {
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

fn is_project_folder(folder: &Path, scope: Option<&str>, cwd: &Path, home: &Path) -> bool {
    if scope == Some("project") {
        return true;
    }
    if scope == Some("user") {
        return false;
    }
    is_project_skill_folder(folder, cwd, home)
}

fn skill_count(folders: &[PathBuf]) -> String {
    format!(
        "{} PDD skill{}",
        folders.len(),
        if folders.len() == 1 { "" } else { "s" }
    )
}

fn skill_names(folders: &[PathBuf]) -> String {
    folders
        .iter()
        .filter_map(|f| f.file_name().map(|n| n.to_string_lossy().into_owned()))
        .collect::<Vec<_>>()
        .join(", ")
}

fn format_retired_names(folders: &[PathBuf]) -> String {
    let names: Vec<String> = folders
        .iter()
        .filter_map(|f| f.file_name().map(|n| n.to_string_lossy().into_owned()))
        .collect();
    if names.len() <= 3 {
        names.join(", ")
    } else {
        format!(
            "{}, +{} more ({} total)",
            names[..2].join(", "),
            names.len() - 2,
            names.len()
        )
    }
}

pub fn format_stale_line(
    found: &Path,
    scope: Option<&str>,
    stale: &str,
    stale_skills: &[StaleSkillEntry],
    version: &str,
    cwd: &Path,
    home: &Path,
) -> String {
    let details = stale_skills
        .iter()
        .map(|s| {
            let v = s.version.as_deref().unwrap_or("unknown");
            if s.state == "older" {
                format!("{} is {v}", s.name)
            } else {
                format!("{} differs (version {v})", s.name)
            }
        })
        .collect::<Vec<_>>()
        .join(", ");
    let detail_part = if details.is_empty() {
        String::new()
    } else {
        format!(" {details}.")
    };
    let cmp_text = if stale == "older" {
        format!("are older than pdd {version}")
    } else {
        format!("differ from the skills of pdd {version}")
    };
    let g_flag = if is_project_folder(found, scope, cwd, home) {
        ""
    } else {
        " -g"
    };
    format!(
        "PDD skills in {} {cmp_text}.{detail_part} For copies installed by pdd in user folders, run: pdd setup. For other copies, run: npx skills add promptdriven/pdd{g_flag} -a codex -a claude-code -y",
        found.display()
    )
}

pub fn format_retired_line(
    folder: &Path,
    scope: Option<&str>,
    retired_skills: &[RetiredSkillEntry],
    version: &str,
    cwd: &Path,
    home: &Path,
) -> String {
    let names = retired_skills
        .iter()
        .map(|r| match r.version.as_deref() {
            Some(v) => format!("{} ({v})", r.name),
            None => r.name.clone(),
        })
        .collect::<Vec<_>>()
        .join(", ");
    let action = if is_project_folder(folder, scope, cwd, home) {
        format!(
            "Remove these retired PDD skill folders from {} and run: npx skills add promptdriven/pdd -a codex -a claude-code -y",
            folder.display()
        )
    } else {
        "Run: pdd setup".to_string()
    };
    format!(
        "Retired PDD skills remain in {} (pdd {version} ships pdd and autopilot): {names}. {action}",
        folder.display()
    )
}

pub struct RunSetupOptions<'a> {
    pub package_root: Option<&'a Path>,
    pub current_bin: Option<&'a Path>,
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub yes: bool,
    pub update: bool,
    pub interactive: bool,
    pub skills_dir: Option<&'a str>,
    pub skip_host_warnings: bool,
}

#[allow(clippy::type_complexity)]
pub struct SetupHooks<'a, R, WOut> {
    /// Step 2: Check PDD Cloud / Prompt Interpreter access when `gh` is signed in.
    pub check_cloud_access: Option<&'a mut dyn FnMut(&mut R, &mut WOut)>,
    /// Step 5: Pre-stage `@promptdriven/runtime-client` (receives `node_supported`; returns `true`
    /// when pre-staging succeeded or was intentionally skipped, `false` on failure).
    pub stage_runtime_client: Option<&'a mut dyn FnMut(bool, &mut WOut) -> bool>,
    /// Step 4: Offer to check/connect PDD Cloud accounts strictly for installed providers
    /// when `cloud_access_active` is `true`.
    pub setup_accounts: Option<&'a mut dyn FnMut(bool, &[&str], &mut R, &mut WOut)>,
    /// Optional interactive repository instruction setup preview/apply.
    pub offer_repo_setup: Option<&'a mut dyn FnMut(&mut R, &mut WOut) -> Result<(), String>>,
    /// Optional command runner override for interactive tool installs and `gh auth login`
    /// in Steps 1-3 (`(program, args, cwd, env, stdout) -> succeeded`).
    pub run_command: Option<
        &'a mut dyn FnMut(&str, &[String], &Path, &BTreeMap<String, String>, &mut WOut) -> bool,
    >,
}

impl<R, WOut> Default for SetupHooks<'_, R, WOut> {
    fn default() -> Self {
        Self {
            check_cloud_access: None,
            stage_runtime_client: None,
            setup_accounts: None,
            offer_repo_setup: None,
            run_command: None,
        }
    }
}

/// Result of Step 2's PDD Cloud access check during `pdd setup`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CloudAccessStatus {
    /// Approved and ready to use hosted commands.
    Approved,
    /// Access request is pending review (or user just joined the waitlist).
    Pending,
    /// Access request was rejected; user needs to resubmit with `pdd request-access`.
    Rejected,
    /// PDD Cloud could not be reached (offline / network error).
    Offline,
    /// Interactive prompt was skipped or non-interactive mode did not verify Cloud access.
    Skipped,
}

struct TeeWriter<'a, W: Write> {
    inner: &'a mut W,
    captured: Vec<u8>,
}

impl<'a, W: Write> TeeWriter<'a, W> {
    fn new(inner: &'a mut W) -> Self {
        Self {
            inner,
            captured: Vec::new(),
        }
    }
}

impl<W: Write> Write for TeeWriter<'_, W> {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        let written = self.inner.write(buf)?;
        self.captured.extend_from_slice(&buf[..written]);
        Ok(written)
    }

    fn flush(&mut self) -> std::io::Result<()> {
        self.inner.flush()
    }
}

pub fn run_setup<R, WOut, WErr>(
    opts: &RunSetupOptions<'_>,
    stdin: R,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> i32
where
    R: BufRead,
    WOut: Write,
    WErr: Write,
{
    run_setup_with_cloud_status(opts, SetupHooks::default(), None, stdin, stdout, stderr)
}

pub fn run_setup_with_hooks<R, WOut, WErr>(
    opts: &RunSetupOptions<'_>,
    hooks: SetupHooks<'_, R, WOut>,
    stdin: R,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> i32
where
    R: BufRead,
    WOut: Write,
    WErr: Write,
{
    run_setup_with_cloud_status(opts, hooks, None, stdin, stdout, stderr)
}

#[allow(clippy::type_complexity)]
pub fn run_setup_with_cloud_status<R, WOut, WErr>(
    opts: &RunSetupOptions<'_>,
    mut hooks: SetupHooks<'_, R, WOut>,
    mut check_cloud_access_status: Option<&mut dyn FnMut(&mut R, &mut WOut) -> CloudAccessStatus>,
    mut stdin: R,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> i32
where
    R: BufRead,
    WOut: Write,
    WErr: Write,
{
    let setup_home = lookup_env_ci(opts.env, "HOME")
        .or_else(|| lookup_env_ci(opts.env, "USERPROFILE"))
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
        .unwrap_or_default();
    let home_str = setup_home.to_string_lossy().into_owned();
    let version = opts
        .package_root
        .and_then(|r| read_json_object_quiet(&r.join("package.json")))
        .and_then(|p| {
            p.get("version")
                .and_then(|v| v.as_str())
                .map(str::to_string)
        })
        .unwrap_or_else(|| BUNDLED_VERSION.to_string());

    let mut effective_env = opts.env.clone();
    let guided_interactive = opts.interactive && !opts.yes && !opts.update && !is_ci_env(&effective_env);

    let mut code = 0;
    let mut gh_installed = false;
    let mut gh_connected = false;
    let mut cloud_access_active = false;
    let mut node_supported = false;
    let mut missing_prereqs: Vec<&'static str> = Vec::new();
    let mut cloud_action: Option<&'static str> = None;
    let mut mcp_skipped = false;
    let mut prestage_failed = false;
    let mut detected_agents: Vec<&'static str> = Vec::new();

    if !opts.update {
        // ── Step 1/6 — Prerequisites (git, Node >= 22.16.0, gh) ─────────────
        let _ = writeln!(stdout, "Step 1/6 — Prerequisites");

        // 1a. git
        match probe_git_on_path(opts.cwd, &effective_env) {
            GitProbeStatus::Working { version: Some(ver) } => {
                let _ = writeln!(stdout, "  ✓ git {ver} found");
            }
            GitProbeStatus::Working { version: None } => {
                let _ = writeln!(stdout, "  ✓ git found");
            }
            status @ (GitProbeStatus::Broken | GitProbeStatus::Missing) => {
                if matches!(status, GitProbeStatus::Broken) {
                    let _ = writeln!(
                        stdout,
                        "  ⚠ git is on PATH but `git --version` failed (e.g. incomplete Xcode Command Line Tools)."
                    );
                } else {
                    let _ = writeln!(stdout, "  ⚠ git is not installed.");
                }
                let mut fixed = false;
                if guided_interactive {
                    if let Some((prog, args)) = prereq_install_command("git", &effective_env) {
                        if ask_yes_default(&mut stdin, stdout, "  Install git now? [Y/n] ") {
                            let ok = run_interactive_command(
                                &mut hooks.run_command,
                                &prog,
                                &args,
                                opts.cwd,
                                &effective_env,
                                stdout,
                            );
                            if ok {
                                match probe_git_on_path(opts.cwd, &effective_env) {
                                    GitProbeStatus::Working { version: Some(ver) } => {
                                        let _ = writeln!(stdout, "  ✓ git {ver} installed");
                                        fixed = true;
                                    }
                                    GitProbeStatus::Working { version: None } => {
                                        let _ = writeln!(stdout, "  ✓ git installed");
                                        fixed = true;
                                    }
                                    _ => {}
                                }
                            }
                            if !fixed {
                                let _ = writeln!(
                                    stdout,
                                    "  ⚠ Could not verify git after installation."
                                );
                            }
                        }
                    }
                }
                if !fixed {
                    missing_prereqs.push("git");
                    let _ = writeln!(stdout, "    Install: {}", os_install_hint("git"));
                }
            }
        }

        // 1b. Node.js >= 22.16.0
        let node_ver = probe_node_version_on_path(opts.cwd, &effective_env);
        match node_ver.as_deref() {
            Some(v) if is_supported_node_version(v) => {
                node_supported = true;
                let _ = writeln!(stdout, "  ✓ Node.js v{v} found (>= {MIN_NODE_VERSION_STR})");
            }
            other => {
                let is_upgrade = other.is_some();
                if let Some(v) = other {
                    let _ = writeln!(
                        stdout,
                        "  ⚠ Node.js v{v} is older than {MIN_NODE_VERSION_STR} (required for Prompt Interpreter and pdd mcp)."
                    );
                } else {
                    let _ = writeln!(
                        stdout,
                        "  ⚠ Node.js >= {MIN_NODE_VERSION_STR} is not installed (required for Prompt Interpreter and pdd mcp)."
                    );
                }
                if guided_interactive {
                    if let Some((prog, args)) = prereq_install_command("node", &effective_env) {
                        let q = if is_upgrade {
                            "  Upgrade to Node.js 22 now? [Y/n] "
                        } else {
                            "  Install Node.js 22 now? [Y/n] "
                        };
                        if ask_yes_default(&mut stdin, stdout, q) {
                            let ok = run_interactive_command(
                                &mut hooks.run_command,
                                &prog,
                                &args,
                                opts.cwd,
                                &effective_env,
                                stdout,
                            );
                            if ok {
                                if cfg!(target_os = "macos") {
                                    for keg in [
                                        "/opt/homebrew/opt/node@22/bin",
                                        "/usr/local/opt/node@22/bin",
                                    ] {
                                        prepend_path_if_missing(&mut effective_env, Path::new(keg));
                                    }
                                }
                                if let Some(new_ver) =
                                    probe_node_version_on_path(opts.cwd, &effective_env)
                                {
                                    if is_supported_node_version(&new_ver) {
                                        node_supported = true;
                                        let _ = writeln!(
                                            stdout,
                                            "  ✓ Node.js v{new_ver} installed (>= {MIN_NODE_VERSION_STR})"
                                        );
                                    }
                                }
                            }
                            if !node_supported {
                                let _ = writeln!(
                                    stdout,
                                    "  ⚠ Could not verify Node.js >= {MIN_NODE_VERSION_STR} after installation."
                                );
                            }
                        }
                    }
                }
                if !node_supported {
                    missing_prereqs.push("Node.js >= 22.16.0");
                    let action = if is_upgrade { "Upgrade" } else { "Install" };
                    let _ = writeln!(stdout, "    {action}: {}", os_install_hint("node"));
                }
            }
        }

        // 1c. GitHub CLI (gh) — required for Prompt Interpreter access
        let (installed, connected) = check_pdd_account_non_blocking(&effective_env, &home_str);
        gh_installed = installed;
        gh_connected = connected;
        if gh_installed {
            if gh_connected && !executable_on_path("gh", &effective_env) {
                let _ = writeln!(
                    stdout,
                    "  ✓ GitHub token detected (for Prompt Interpreter access)"
                );
            } else {
                let _ = writeln!(stdout, "  ✓ GitHub CLI (gh) found");
            }
        } else {
            let _ = writeln!(
                stdout,
                "  ⚠ GitHub CLI (gh) is not installed (required for Prompt Interpreter access)."
            );
            if guided_interactive {
                if let Some((prog, args)) = prereq_install_command("gh", &effective_env) {
                    if ask_yes_default(&mut stdin, stdout, "  Install GitHub CLI (gh) now? [Y/n] ")
                    {
                        let ok = run_interactive_command(
                            &mut hooks.run_command,
                            &prog,
                            &args,
                            opts.cwd,
                            &effective_env,
                            stdout,
                        );
                        if ok {
                            let (now_installed, now_connected) =
                                check_pdd_account_non_blocking(&effective_env, &home_str);
                            gh_installed = now_installed;
                            gh_connected = now_connected;
                            if gh_installed {
                                let _ = writeln!(stdout, "  ✓ GitHub CLI (gh) installed");
                            }
                        }
                        if !gh_installed {
                            let _ = writeln!(
                                stdout,
                                "  ⚠ Could not verify GitHub CLI (gh) after installation."
                            );
                        }
                    }
                }
            }
            if !gh_installed {
                let _ = writeln!(stdout, "    Install: {}", os_install_hint("gh"));
            }
        }

        // ── Step 2/6 — Prompt Interpreter access (required, not optional) ───
        let _ = writeln!(stdout, "\nStep 2/6 — Prompt Interpreter access");
        if !gh_installed && !gh_connected {
            let _ = writeln!(
                stdout,
                "  ⚠ GitHub CLI (gh) is required to sign in for Prompt Interpreter access."
            );
            let _ = writeln!(
                stdout,
                "    Install gh, then run `gh auth login` and `pdd request-access`."
            );
        } else {
            if !gh_connected {
                let _ = writeln!(
                    stdout,
                    "  ⚠ GitHub CLI (gh) is not signed in (required for Prompt Interpreter access)."
                );
                if guided_interactive {
                    if ask_yes_default(
                        &mut stdin,
                        stdout,
                        "  Sign in with gh auth login now? [Y/n] ",
                    ) {
                        let login_args = vec!["auth".to_string(), "login".to_string()];
                        let ok = run_interactive_command(
                            &mut hooks.run_command,
                            "gh",
                            &login_args,
                            opts.cwd,
                            &effective_env,
                            stdout,
                        );
                        if ok {
                            let (_, now_connected) =
                                check_pdd_account_non_blocking(&effective_env, &home_str);
                            gh_connected = now_connected;
                            if gh_connected {
                                let _ = writeln!(stdout, "  ✓ Signed in with GitHub CLI (gh).");
                            } else {
                                let _ = writeln!(
                                    stdout,
                                    "  • GitHub sign-in not detected yet; run `gh auth login` later."
                                );
                            }
                        } else {
                            let _ = writeln!(
                                stdout,
                                "  • Could not complete `gh auth login`; run it later to enable Prompt Interpreter access."
                            );
                        }
                    } else {
                        let _ = writeln!(
                            stdout,
                            "  • Skipped. Run `gh auth login` later to enable Prompt Interpreter access."
                        );
                    }
                } else {
                    let _ = writeln!(
                        stdout,
                        "  • Run `gh auth login`, then `pdd request-access` to enable Prompt Interpreter access."
                    );
                }
            } else {
                let _ = writeln!(stdout, "  ✓ GitHub sign-in detected.");
            }

            if gh_connected {
                if let Some(ref mut hook) = check_cloud_access_status {
                    match hook(&mut stdin, stdout) {
                        CloudAccessStatus::Approved => {
                            cloud_access_active = true;
                        }
                        CloudAccessStatus::Pending => {
                            cloud_action = Some("Prompt Interpreter access (pending review)");
                        }
                        CloudAccessStatus::Rejected => {
                            cloud_action = Some("Prompt Interpreter access (not approved)");
                        }
                        CloudAccessStatus::Offline => {
                            cloud_action = Some("Prompt Interpreter access (offline)");
                        }
                        CloudAccessStatus::Skipped => {
                            cloud_action = Some("Prompt Interpreter access");
                        }
                    }
                } else if let Some(ref mut hook) = hooks.check_cloud_access {
                    hook(&mut stdin, stdout);
                } else {
                    cloud_action = Some("Prompt Interpreter access");
                    let _ = writeln!(
                        stdout,
                        "  • Check or request Prompt Interpreter access with `pdd request-access`."
                    );
                }
            }
        }

        // ── Step 3/6 — Coding agent detection & install (BEFORE skills/MCP) ─
        let _ = writeln!(stdout, "\nStep 3/6 — Coding agents");
        detected_agents = detect_installed_agents(&setup_home, &effective_env);

        let installable_agents: [(&str, &str, Option<(&str, &[&str])>); 3] = [
            ("codex", "Codex", Some(("npm", &["i", "-g", "@openai/codex"]))),
            (
                "claude",
                "Claude Code",
                Some(("npm", &["i", "-g", "@anthropic-ai/claude-code"])),
            ),
            ("agy", "Antigravity", None),
        ];

        let pick_and_install = |choices: &[(&str, &str, Option<(&str, &[&str])>)],
                                    stdin: &mut R,
                                    stdout: &mut WOut,
                                    run_cmd: &mut Option<
            &mut dyn FnMut(&str, &[String], &Path, &BTreeMap<String, String>, &mut WOut) -> bool,
        >,
                                    env: &mut BTreeMap<String, String>| {
            for (idx, (_, label, _)) in choices.iter().enumerate() {
                let _ = writeln!(stdout, "    {}) {label}", idx + 1);
            }
            let skip_idx = choices.len() + 1;
            let _ = writeln!(stdout, "    {skip_idx}) Skip");
            let prompt = format!("  Choose [1-{skip_idx}]: ");
            let Some(raw) = ask_line(stdin, stdout, &prompt) else {
                return;
            };
            let trimmed = raw.trim().to_ascii_lowercase();
            let chosen = trimmed
                .parse::<usize>()
                .ok()
                .and_then(|n| n.checked_sub(1))
                .and_then(|idx| choices.get(idx))
                .or_else(|| {
                    choices
                        .iter()
                        .find(|(id, label, _)| *id == trimmed || label.eq_ignore_ascii_case(&trimmed))
                });
            let Some(&(id, label, cmd_spec)) = chosen else {
                let _ = writeln!(stdout, "  • Skipped coding agent installation.");
                return;
            };
            match cmd_spec {
                Some((prog, args)) => {
                    if !executable_on_path(prog, env) {
                        let _ = writeln!(
                            stdout,
                            "  ⚠ `{prog}` is not available on PATH; install Node.js >= {MIN_NODE_VERSION_STR} first, then run `npm i -g {}`.",
                            args.last().copied().unwrap_or("")
                        );
                        return;
                    }
                    let arg_vec: Vec<String> = args.iter().map(|s| (*s).to_string()).collect();
                    let _ = writeln!(stdout, "  • Installing {label}...");
                    let ok = run_interactive_command(run_cmd, prog, &arg_vec, opts.cwd, env, stdout);
                    if !ok {
                        let _ = writeln!(
                            stdout,
                            "  ⚠ Could not install {label} automatically (id: {id}). Install it manually and rerun `pdd setup`."
                        );
                    }
                }
                None => {
                    let _ = writeln!(
                        stdout,
                        "  • Download Antigravity from https://antigravity.google"
                    );
                }
            }
        };

        if !detected_agents.is_empty() {
            let names: Vec<&str> = detected_agents.iter().map(|a| agent_display_name(a)).collect();
            let _ = writeln!(stdout, "  ✓ Found {}.", names.join(", "));
            if guided_interactive {
                let uninstalled: Vec<_> = installable_agents
                    .iter()
                    .copied()
                    .filter(|(id, _, _)| !detected_agents.contains(id))
                    .collect();
                if !uninstalled.is_empty()
                    && ask_no_default(&mut stdin, stdout, "  Install another coding agent? [y/N] ")
                {
                    pick_and_install(
                        &uninstalled,
                        &mut stdin,
                        stdout,
                        &mut hooks.run_command,
                        &mut effective_env,
                    );
                    detected_agents = detect_installed_agents(&setup_home, &effective_env);
                    if !detected_agents.is_empty() {
                        let updated_names: Vec<&str> =
                            detected_agents.iter().map(|a| agent_display_name(a)).collect();
                        let _ = writeln!(stdout, "  ✓ Found {}.", updated_names.join(", "));
                    }
                }
            }
        } else if guided_interactive {
            if ask_yes_default(
                &mut stdin,
                stdout,
                "  No coding agent CLI found. Install one now? [Y/n] ",
            ) {
                pick_and_install(
                    &installable_agents,
                    &mut stdin,
                    stdout,
                    &mut hooks.run_command,
                    &mut effective_env,
                );
                detected_agents = detect_installed_agents(&setup_home, &effective_env);
                if !detected_agents.is_empty() {
                    let updated_names: Vec<&str> =
                        detected_agents.iter().map(|a| agent_display_name(a)).collect();
                    let _ = writeln!(stdout, "  ✓ Found {}.", updated_names.join(", "));
                }
            } else {
                let _ = writeln!(
                    stdout,
                    "  • Skipped. Install Codex, Claude Code, or Antigravity anytime later."
                );
            }
        } else {
            let _ = writeln!(
                stdout,
                "  • No coding agent CLI found (claude, codex, agy, gemini)."
            );
            let _ = writeln!(
                stdout,
                "    Codex: npm i -g @openai/codex  |  Claude Code: npm i -g @anthropic-ai/claude-code  |  Antigravity: https://antigravity.google"
            );
        }

        // ── Step 4/6 — PDD Cloud accounts (strictly installed providers) ────
        let _ = writeln!(stdout, "\nStep 4/6 — PDD Cloud accounts");
        if !cloud_access_active {
            let _ = writeln!(
                stdout,
                "  • PDD Cloud accounts: available once Prompt Interpreter access is active"
            );
        } else {
            let installed_providers: Vec<&str> = ["codex", "claude", "agy"]
                .into_iter()
                .filter(|p| detected_agents.contains(p))
                .collect();
            if installed_providers.is_empty() {
                let _ = writeln!(
                    stdout,
                    "  • No supported coding agent installed yet (codex, claude, agy); skipping PDD Cloud accounts."
                );
            } else if let Some(ref mut hook) = hooks.setup_accounts {
                hook(true, &installed_providers, &mut stdin, stdout);
            } else {
                let _ = writeln!(
                    stdout,
                    "  • Connect PDD Cloud accounts anytime with `pdd accounts add --provider <codex|claude|agy>` or `pdd accounts accept <CODE>`."
                );
            }
        }

        // ── Step 5/6 — Skills, MCP, runtime client & Prompt Space default ───
        let _ = writeln!(stdout, "\nStep 5/6 — Skills, MCP & Prompt Space default");
    }

    let claude_config_dir = parse_abs_env_path(&effective_env, "CLAUDE_CONFIG_DIR");
    let codex_home = parse_abs_env_path(&effective_env, "CODEX_HOME");
    let show_path = |folder: &Path| {
        display_path(
            &folder.to_string_lossy(),
            (!home_str.is_empty()).then_some(home_str.as_str()),
        )
    };

    let skill_opts = SetupSkillsOptions {
        package_root: opts.package_root,
        cwd: opts.cwd,
        home: &setup_home,
        claude_config_dir: claude_config_dir.as_deref(),
        codex_home: codex_home.as_deref(),
        skills_dir: opts.skills_dir,
        env: &effective_env,
    };
    let mut reported_stale_roots = HashSet::new();
    match setup_skills(&skill_opts) {
        Ok(results) => {
            for res in &results {
                if !res.removed.is_empty() {
                    let _ = writeln!(
                        stdout,
                        "Removed retired PDD skills from {}: {}",
                        show_path(&res.root),
                        format_retired_names(&res.removed)
                    );
                }
                if res.plugin_managed {
                    if !opts.update {
                        let shown = res
                            .found
                            .as_deref()
                            .map(show_path)
                            .unwrap_or_else(|| show_path(&res.root));
                        let _ = writeln!(
                            stdout,
                            "PDD skills for {} are managed by an installed plugin ({shown}). Skipping duplicate copy.",
                            res.agent
                        );
                    }
                    if let Some(ref err) = res.error {
                        let _ = writeln!(
                            stderr,
                            "pdd setup: the PDD skills could not be cleaned in {} ({err}).",
                            res.root.display()
                        );
                        code = 1;
                    }
                    continue;
                }
                if !res.updated.is_empty() {
                    let _ = writeln!(
                        stdout,
                        "Updated {} in {}: {}",
                        skill_count(&res.updated),
                        show_path(&res.root),
                        skill_names(&res.updated)
                    );
                }
                if let (Some(ref found), Some(ref stale)) = (&res.found, &res.stale) {
                    reported_stale_roots.insert(canonical_path(found));
                    let _ = writeln!(
                        stdout,
                        "{}",
                        format_stale_line(
                            found,
                            None,
                            stale,
                            &res.stale_skills,
                            &version,
                            opts.cwd,
                            &setup_home
                        )
                    );
                } else if let Some(ref found) = res.found {
                    if !opts.update {
                        let _ = writeln!(stdout, "PDD skills found in {}", show_path(found));
                    }
                } else if !res.installed.is_empty() {
                    let _ = writeln!(
                        stdout,
                        "Installed {} to {}: {}",
                        skill_count(&res.installed),
                        show_path(&res.root),
                        skill_names(&res.installed)
                    );
                }
                if !res.collisions.is_empty() {
                    let _ = writeln!(
                        stdout,
                        "Warning: skipped {} in {} because an existing non-PDD skill folder with the same name was found (left untouched).",
                        skill_names(&res.collisions),
                        show_path(&res.root)
                    );
                }
                if let Some(ref err) = res.error {
                    let _ = writeln!(
                        stderr,
                        "pdd setup: the PDD skills could not be installed in {} ({err}).",
                        res.root.display()
                    );
                    code = 1;
                }
            }
            if opts.update && opts.skills_dir.is_none() {
                if let Ok(rows) = find_skills(
                    opts.package_root,
                    opts.cwd,
                    &setup_home,
                    claude_config_dir.as_deref(),
                    codex_home.as_deref(),
                ) {
                    let mut seen_extra = HashSet::new();
                    for row in rows {
                        let Some(folder) = row.found.as_deref().or(row.root.as_deref()) else {
                            continue;
                        };
                        let key = canonical_path(folder);
                        let has_older = row.stale.as_deref() == Some("older")
                            || row.stale_skills.iter().any(|s| s.state == "older");
                        if row.found.is_some()
                            && has_older
                            && !reported_stale_roots.contains(&key)
                            && seen_extra.insert(format!("stale:{}", key.display()))
                        {
                            let _ = writeln!(
                                stdout,
                                "{}",
                                format_stale_line(
                                    folder,
                                    row.scope.as_deref(),
                                    row.stale.as_deref().unwrap_or("older"),
                                    &row.stale_skills,
                                    &version,
                                    opts.cwd,
                                    &setup_home
                                )
                            );
                        }
                        if !row.retired_skills.is_empty()
                            && seen_extra.insert(format!("retired:{}", key.display()))
                        {
                            let _ = writeln!(
                                stdout,
                                "{}",
                                format_retired_line(
                                    folder,
                                    row.scope.as_deref(),
                                    &row.retired_skills,
                                    &version,
                                    opts.cwd,
                                    &setup_home
                                )
                            );
                        }
                    }
                }
            }
        }
        Err(err) => {
            let _ = writeln!(stderr, "pdd setup: skills sync failed. Reason: {err}");
            code = 1;
        }
    }

    let (pdd_command, pdd_args) =
        resolve_mcp_command_and_args(opts.current_bin, opts.package_root, &effective_env);
    let mcp_opts = SetupMcpOptions {
        env: &effective_env,
        pdd_command,
        pdd_args,
        interactive: opts.interactive,
        yes: opts.yes,
        update_only: opts.update,
    };
    let mut mcp_tee = TeeWriter::new(&mut *stdout);
    if setup_agent_mcp(&mcp_opts, &mut stdin, &mut mcp_tee, &mut *stderr) != 0 {
        code = 1;
    }
    if !opts.update
        && String::from_utf8_lossy(&mcp_tee.captured).contains("PDD MCP registration skipped")
    {
        mcp_skipped = true;
    }
    drop(mcp_tee);
    if !opts.update {
        if let Some(ref mut hook) = hooks.stage_runtime_client {
            if !hook(node_supported, stdout) {
                prestage_failed = true;
            }
        }
        if guided_interactive && !detected_agents.is_empty() {
            let names: Vec<&str> = detected_agents.iter().map(|a| agent_display_name(a)).collect();
            let prompt = format!(
                "  Start in Prompt Space by default in {}? [Y/n] ",
                names.join(", ")
            );
            if ask_yes_default(&mut stdin, stdout, &prompt) {
                match apply_global_prompt_space_default(&setup_home, &effective_env, &detected_agents)
                {
                    Ok(outcome) => {
                        for path in &outcome.updated_files {
                            let _ = writeln!(
                                stdout,
                                "  ✓ Updated Prompt Space instructions in {}.",
                                show_path(path)
                            );
                        }
                        for path in &outcome.unchanged_files {
                            let _ = writeln!(
                                stdout,
                                "  ✓ Prompt Space instructions already current in {}.",
                                show_path(path)
                            );
                        }
                    }
                    Err(err) => {
                        let _ = writeln!(stderr, "pdd setup: {err}");
                        code = 1;
                    }
                }
            } else {
                let _ = writeln!(
                    stdout,
                    "  • Skipped global Prompt Space default. Run `pdd init` inside any repo anytime."
                );
            }
        }
    }

    if !opts.update && !opts.skip_host_warnings {
        let diag_opts = DiagnoseHostOptions {
            package_root: opts.package_root,
            current_bin: opts.current_bin,
            cwd: opts.cwd,
            env: &effective_env,
            home: (!setup_home.as_os_str().is_empty()).then_some(setup_home.as_path()),
            check_login_shells: true,
            probe_timeout_ms: None,
            max_version_dirs: None,
            max_probes: None,
            system_roots: None,
            login_shells: None,
            uid_override: None,
            spawn_override: None,
        };
        let host_warnings = format_host_install_warnings(&diag_opts);
        for warning in &host_warnings {
            let _ = writeln!(stderr, "{warning}");
        }
        if host_warnings.is_empty() {
            for message in path_diagnostic(
                opts.package_root,
                opts.current_bin,
                opts.cwd,
                &effective_env,
                "setup",
            ) {
                let _ = writeln!(stderr, "{message}");
            }
        }
    }

    // ── Optional interactive repository setup ───────────────────────────────
    if !opts.update {
        if let Some(ref mut hook) = hooks.offer_repo_setup {
            if let Err(err) = hook(&mut stdin, stdout) {
                let _ = writeln!(stderr, "pdd setup: {err}");
                code = 1;
            }
        }
    }

    // ── Step 6/6 — Clean Ready Screen ───────────────────────────────────────
    if !opts.update {
        let mut still_needed = missing_prereqs.clone();
        if !gh_connected {
            if !gh_installed {
                still_needed.push("GitHub CLI (gh)");
            } else {
                still_needed.push("GitHub CLI (gh) sign-in");
            }
        }
        if !cloud_access_active {
            if let Some(reason) = cloud_action {
                still_needed.push(reason);
            } else if !gh_connected {
                still_needed.push("Prompt Interpreter access");
            }
        }
        if mcp_skipped {
            still_needed.push("MCP registration");
        }
        if prestage_failed {
            still_needed.push("@promptdriven/runtime-client");
        }
        if detected_agents.is_empty() {
            still_needed.push("coding agent CLI");
        }

        if code == 0 && still_needed.is_empty() {
            let _ = writeln!(stdout, "\nStep 6/6 — Ready!");
            let direct_cmds: Vec<&str> = detected_agents.to_vec();
            let cloud_cmds: Vec<String> = detected_agents
                .iter()
                .filter(|a| matches!(**a, "codex" | "claude" | "agy"))
                .map(|a| format!("pdd {a}"))
                .collect();
            let direct_str = direct_cmds.join(" / ");
            if cloud_cmds.is_empty() {
                let _ = writeln!(stdout, "  Open any folder and run `{direct_str}`.");
            } else {
                let _ = writeln!(
                    stdout,
                    "  Open any folder and run `{direct_str}` (or `{}` with PDD Cloud accounts).",
                    cloud_cmds.join(" / ")
                );
            }
            let _ = writeln!(
                stdout,
                "  Describe what you want to build — your agent will build and run it live in Prompt Space first."
            );
            let _ = writeln!(
                stdout,
                "  Run `pdd init` inside a repo to share these rules with teammates, or `pdd help` for CLI commands."
            );
        } else {
            let detail = if still_needed.is_empty() {
                "see errors above".to_string()
            } else {
                still_needed.join(", ")
            };
            let _ = writeln!(stdout, "\nStep 6/6 — Setup incomplete — still needed: {detail}");
            let _ = writeln!(
                stdout,
                "  Run `pdd setup` again (or `pdd doctor` to check)."
            );
        }
    }
    code
}

#[cfg(test)]
mod mcp_node_path_tests {
    use super::*;
    use std::collections::HashSet;

    #[test]
    fn normalizes_homebrew_volta_and_ephemeral_fnm_node_paths() {
        let existing: HashSet<&str> = [
            "/opt/homebrew/Cellar/node/22.16.0/bin/node",
            "/opt/homebrew/bin/node",
            "/opt/homebrew/Cellar/node@22/22.18.0/bin/node",
            "/opt/homebrew/opt/node@22/bin/node",
            "/usr/local/Cellar/node/22.16.0/bin/node",
            "/usr/local/bin/node",
            "/usr/local/Cellar/node@22/22.18.0/bin/node",
            "/usr/local/opt/node@22/bin/node",
            "/Users/dev/.volta/tools/image/node/22.16.0/bin/node",
            "/Users/dev/.volta/bin/node",
            "/var/folders/xx/fnm_multishells/12345_1700000000/bin/node",
            "/usr/bin/node",
        ]
        .into_iter()
        .collect();
        let has = |p: &Path| existing.contains(p.to_str().unwrap_or(""));

        // 1. Apple Silicon Homebrew Cellar -> /opt/homebrew/bin/node
        assert_eq!(
            normalize_mcp_node_exec_path("/opt/homebrew/Cellar/node/22.16.0/bin/node", has)
                .as_deref(),
            Some("/opt/homebrew/bin/node")
        );
        // 1b. Apple Silicon Homebrew versioned Cellar node@22 -> /opt/homebrew/opt/node@22/bin/node
        assert_eq!(
            normalize_mcp_node_exec_path("/opt/homebrew/Cellar/node@22/22.18.0/bin/node", has)
                .as_deref(),
            Some("/opt/homebrew/opt/node@22/bin/node")
        );
        // 2. Intel Homebrew Cellar -> /usr/local/bin/node
        assert_eq!(
            normalize_mcp_node_exec_path("/usr/local/Cellar/node/22.16.0/bin/node", has).as_deref(),
            Some("/usr/local/bin/node")
        );
        // 2b. Intel Homebrew versioned Cellar node@22 -> /usr/local/opt/node@22/bin/node
        assert_eq!(
            normalize_mcp_node_exec_path("/usr/local/Cellar/node@22/22.18.0/bin/node", has)
                .as_deref(),
            Some("/usr/local/opt/node@22/bin/node")
        );
        // 3. Volta version-pinned image -> <prefix>/.volta/bin/node
        assert_eq!(
            normalize_mcp_node_exec_path(
                "/Users/dev/.volta/tools/image/node/22.16.0/bin/node",
                has
            )
            .as_deref(),
            Some("/Users/dev/.volta/bin/node")
        );
        // 4. Ephemeral fnm_multishells temp path -> None (falls back to "node")
        assert_eq!(
            normalize_mcp_node_exec_path(
                "/var/folders/xx/fnm_multishells/12345_1700000000/bin/node",
                has
            ),
            None
        );

        // If stable shim/symlink does not exist, preserve working absolute binary path.
        let only_cellar = |p: &Path| p == Path::new("/opt/homebrew/Cellar/node/22.16.0/bin/node");
        assert_eq!(
            normalize_mcp_node_exec_path("/opt/homebrew/Cellar/node/22.16.0/bin/node", only_cellar)
                .as_deref(),
            Some("/opt/homebrew/Cellar/node/22.16.0/bin/node")
        );

        // Normal stable absolute path is kept unchanged.
        assert_eq!(
            normalize_mcp_node_exec_path("/usr/bin/node", has).as_deref(),
            Some("/usr/bin/node")
        );
    }

    #[test]
    fn resolve_mcp_command_and_args_normalizes_real_volta_and_skips_fnm() {
        let tmp = tempfile::tempdir().unwrap();
        let pkg_root = tmp.path().join("node_modules/@promptdriven/pdd");
        let platform_bin = tmp
            .path()
            .join("node_modules/@promptdriven/pdd-linux-x64/bin/pdd");
        std::fs::create_dir_all(pkg_root.join("bin")).unwrap();
        std::fs::create_dir_all(platform_bin.parent().unwrap()).unwrap();
        let pdd_mjs = pkg_root.join("bin/pdd.mjs");
        std::fs::write(&pdd_mjs, "#!/usr/bin/env node\n").unwrap();
        std::fs::write(&platform_bin, b"\x7fELF").unwrap();

        let volta_image_node = tmp
            .path()
            .join("home/.volta/tools/image/node/22.16.0/bin/node");
        let volta_shim_node = tmp.path().join("home/.volta/bin/node");
        std::fs::create_dir_all(volta_image_node.parent().unwrap()).unwrap();
        std::fs::create_dir_all(volta_shim_node.parent().unwrap()).unwrap();
        std::fs::write(&volta_image_node, "").unwrap();
        std::fs::write(&volta_shim_node, "").unwrap();

        let mut env = BTreeMap::new();
        env.insert("PDD_LAUNCHER".to_string(), "npm-native".to_string());
        env.insert(
            "PDD_NODE_EXEC_PATH".to_string(),
            volta_image_node.to_string_lossy().into_owned(),
        );
        let (cmd, args) = resolve_mcp_command_and_args(Some(&platform_bin), Some(&pkg_root), &env);
        assert_eq!(cmd, volta_shim_node.to_string_lossy());
        assert_eq!(
            args,
            vec![pdd_mjs.to_string_lossy().into_owned(), "mcp".to_string()]
        );

        let fnm_node = tmp.path().join("fnm_multishells/999_1/bin/node");
        std::fs::create_dir_all(fnm_node.parent().unwrap()).unwrap();
        std::fs::write(&fnm_node, "").unwrap();
        env.insert(
            "PDD_NODE_EXEC_PATH".to_string(),
            fnm_node.to_string_lossy().into_owned(),
        );
        let (cmd2, _) = resolve_mcp_command_and_args(Some(&platform_bin), Some(&pkg_root), &env);
        assert_eq!(cmd2, "node");
    }

    #[test]
    fn setup_reports_unmarked_autopilot_collision_without_overwriting_or_suggesting_npx() {
        let tmp = tempfile::tempdir().unwrap();
        let home = tmp.path().join("home");
        let cwd = tmp.path().join("repo");
        let custom_dir = tmp.path().join("skills");
        let user_autopilot = custom_dir.join("autopilot");
        std::fs::create_dir_all(&home).unwrap();
        std::fs::create_dir_all(&cwd).unwrap();
        std::fs::create_dir_all(&user_autopilot).unwrap();
        let user_content = "---\nname: autopilot\n---\nMy own unrelated autopilot skill.\n";
        std::fs::write(user_autopilot.join("SKILL.md"), user_content).unwrap();

        let mut env = BTreeMap::new();
        env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
        env.insert("PATH".to_string(), String::new());

        let skills_dir_str = custom_dir.to_string_lossy().into_owned();
        let opts = RunSetupOptions {
            package_root: None,
            cwd: &cwd,
            env: &env,
            current_bin: None,
            skills_dir: Some(&skills_dir_str),
            yes: true,
            update: false,
            interactive: false,
            skip_host_warnings: true,
        };

        // Run twice: first installs `pdd`, second re-checks existing `pdd` + user `autopilot`.
        for run_idx in 0..2 {
            let mut stdout = Vec::new();
            let mut stderr = Vec::new();
            let code = run_setup(&opts, std::io::Cursor::new(""), &mut stdout, &mut stderr);
            assert_eq!(
                code,
                0,
                "run {run_idx} stderr={}",
                String::from_utf8_lossy(&stderr)
            );
            let out = String::from_utf8_lossy(&stdout);
            assert!(
                out.contains("Warning: skipped autopilot in")
                    && out.contains("existing non-PDD skill folder"),
                "run {run_idx} should report name collision warning: {out}"
            );
            assert!(
                !out.contains("npx skills add"),
                "run {run_idx} must never suggest npx overwrite for user skill: {out}"
            );
            assert_eq!(
                std::fs::read_to_string(user_autopilot.join("SKILL.md")).unwrap(),
                user_content,
                "user's unmarked autopilot skill must remain untouched"
            );
            assert!(custom_dir.join("pdd/SKILL.md").is_file());
        }
    }
}
