// Prompt: prompts/cli/doctor.prompt.md

pub mod agents;
pub mod doctor;
pub mod guided;
pub mod install;
pub mod mcp;
pub mod project;
pub mod release;
pub mod skills;
pub mod uninstall;
mod uninstall_format;

#[cfg(all(test, unix))]
#[path = "../../test-support/executable.rs"]
mod test_executable;

use doctor::{
    has_gh_hosts_config, is_supported_node_version, probe_git_on_path, probe_node_version_on_path,
    GitProbeStatus, MIN_NODE_VERSION_STR,
};
use guided::{
    account_steps, agent_display_name, detect_installed_agents, detect_privilege,
    format_next_steps, host_os, install_step, prereq_step, start_line, step_check_approval,
    step_gh_login, step_install_agents, step_request_access, step_update_access_request,
    steps_left_line, Installer, AGENT_GUIDE, ANTIGRAVITY_URL, INSTALLABLE_AGENTS, NO_INSTALL_ENV,
};
pub use guided::{
    parse_agent_option, parse_agent_picks, prereq_install_plan, InstallPlan, NextStep,
    PackageManagers, Privilege, RunCommandHook,
};
use install::path_diag::{
    format_host_install_warnings, path_diagnostic, resolve_npm_launcher_entry, DiagnoseHostOptions,
};
use mcp::{setup_agent_mcp, SetupMcpOptions};
use pdd_infra::fs_safe::read_json_object_quiet;
use pdd_infra::path::display_path;
use pdd_infra::subprocess::{lookup_env_ci, run_direct_command};
use pdd_runtime::client::auth::read_gh_token;
use pdd_runtime::telemetry::{
    apply_telemetry_preference_with_options, resolve_telemetry_setting_in_home, TelemetrySetting,
    TelemetrySource,
};
use project::{apply_global_prompt_space_default, refresh_existing_global_pdd_blocks};
use skills::{
    canonical_path, executable_on_path, find_skills, format_cli_skill_skew_warnings,
    has_antigravity_install, has_claude_code_install, is_project_skill_folder, parse_abs_env_path,
    setup_skills, NewerSkillEntry, RetiredSkillEntry, SetupSkillsOptions, StaleSkillEntry,
    BUNDLED_VERSION,
};
use std::collections::{BTreeMap, HashSet};
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};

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
    /// Coding agents to install when missing (`--agent`), in any mode.
    pub agents: &'a [&'a str],
    /// Apply the Prompt Space default without asking.
    pub prompt_space: bool,
}

#[allow(clippy::type_complexity)]
pub struct SetupHooks<'a, R, WOut> {
    /// Step 2: Check PDD Cloud / Prompt Interpreter access when `gh` is signed in.
    pub check_cloud_access: Option<&'a mut dyn FnMut(&mut R, &mut WOut)>,
    /// Step 5: Pre-stage `@promptdriven/runtime-client` (receives `node_supported`; returns `true`
    /// when pre-staging succeeded or was intentionally skipped, `false` on failure).
    pub stage_runtime_client: Option<&'a mut dyn FnMut(bool, &mut WOut) -> bool>,
    /// Step 4: Offer to check/connect PDD Cloud accounts strictly for installed providers
    /// when `cloud_access_active` is `true`. Returns the providers still without an account.
    pub setup_accounts: Option<&'a mut dyn FnMut(bool, &[&str], &mut R, &mut WOut) -> Vec<String>>,
    /// Optional interactive repository instruction setup preview/apply.
    pub offer_repo_setup: Option<&'a mut dyn FnMut(&mut R, &mut WOut) -> Result<(), String>>,
    /// Optional command runner override for tool installs, `sudo`, and `gh auth login`
    /// in Steps 1-3 (`(program, args, cwd, env, stdout) -> succeeded`).
    pub run_command: Option<&'a mut RunCommandHook<'a, WOut>>,
    /// Privilege override for installs (detected from the user id and `sudo` when `None`).
    pub privilege: Option<Privilege>,
}

impl<R, WOut> Default for SetupHooks<'_, R, WOut> {
    fn default() -> Self {
        Self {
            check_cloud_access: None,
            stage_runtime_client: None,
            setup_accounts: None,
            offer_repo_setup: None,
            run_command: None,
            privilege: None,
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

    let effective_env = opts.env.clone();
    let is_ci = is_ci_env(&effective_env);
    let guided_interactive = opts.interactive && !opts.yes && !opts.update && !is_ci;
    // `--yes` answers every machine setup question, with or without a terminal.
    let asker = Asker {
        guided: guided_interactive,
        auto: opts.yes && !opts.update,
    };
    let privilege = hooks
        .privilege
        .unwrap_or_else(|| detect_privilege(&effective_env));
    let no_install = effective_env
        .get(NO_INSTALL_ENV)
        .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"));
    let mut installer = Installer::new(
        &mut hooks.run_command,
        privilege,
        opts.interactive,
        no_install,
    );
    let pms = PackageManagers::detect(&effective_env);

    let mut code = 0;
    let mut gh_connected = false;
    let mut cloud_access_active = false;
    let mut node_supported = false;
    let mut next = NextPlan::default();
    let mut mcp_skipped = false;
    let mut has_newer_skills = false;
    let mut prestage_failed = false;
    let mut detected_agents: Vec<&'static str> = Vec::new();

    if !opts.update {
        // ── Step 1/6 — Prerequisites (git, Node >= 22.16.0, gh) ─────────────
        let _ = writeln!(stdout, "Step 1/6 — Prerequisites");

        // 1a. git
        let git_status = probe_git_on_path(opts.cwd, &effective_env);
        if let GitProbeStatus::Working { version } = &git_status {
            let _ = writeln!(
                stdout,
                "  ✓ git{} found",
                version_suffix(version.as_deref())
            );
        } else {
            if matches!(git_status, GitProbeStatus::Broken) {
                let _ = writeln!(
                    stdout,
                    "  ⚠ git is on PATH but `git --version` failed (e.g. incomplete Xcode Command Line Tools)."
                );
            } else {
                let _ = writeln!(stdout, "  ⚠ git is not installed.");
            }
            let mut fixed = false;
            if let Some(plan) = prereq_install_plan("git", host_os(), privilege, pms) {
                if asker.wants(&mut stdin, stdout, "  Install git now? [Y/n] ")
                    && installer.install("git", "git", &plan, opts.cwd, &effective_env, stdout)
                {
                    if let GitProbeStatus::Working { version } =
                        probe_git_on_path(opts.cwd, &effective_env)
                    {
                        let _ = writeln!(
                            stdout,
                            "  ✓ git{} installed",
                            version_suffix(version.as_deref())
                        );
                        fixed = true;
                    } else {
                        let _ = writeln!(stdout, "  ⚠ Could not verify git after installation.");
                    }
                }
            }
            if !fixed {
                next.prereqs
                    .push(prereq_step("git", privilege, &effective_env));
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
                if let Some(plan) = prereq_install_plan("node", host_os(), privilege, pms) {
                    let q = if is_upgrade {
                        "  Upgrade to Node.js 22 now? [Y/n] "
                    } else {
                        "  Install Node.js 22 now? [Y/n] "
                    };
                    if asker.wants(&mut stdin, stdout, q)
                        && installer.install(
                            "node",
                            "Node.js 22",
                            &plan,
                            opts.cwd,
                            &effective_env,
                            stdout,
                        )
                    {
                        match probe_node_version_on_path(opts.cwd, &effective_env) {
                            Some(new_ver) if is_supported_node_version(&new_ver) => {
                                node_supported = true;
                                let _ = writeln!(
                                    stdout,
                                    "  ✓ Node.js v{new_ver} installed (>= {MIN_NODE_VERSION_STR})"
                                );
                            }
                            _ => {
                                let _ = writeln!(
                                    stdout,
                                    "  ⚠ Could not verify Node.js >= {MIN_NODE_VERSION_STR} after installation."
                                );
                            }
                        }
                    }
                }
                if !node_supported {
                    next.prereqs
                        .push(prereq_step("node", privilege, &effective_env));
                }
            }
        }

        // 1c. GitHub CLI (gh) — required for Prompt Interpreter access
        let mut gh_installed;
        (gh_installed, gh_connected) = check_pdd_account_non_blocking(&effective_env, &home_str);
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
            if let Some(plan) = prereq_install_plan("gh", host_os(), privilege, pms) {
                if asker.wants(&mut stdin, stdout, "  Install GitHub CLI (gh) now? [Y/n] ")
                    && installer.install(
                        "gh",
                        "GitHub CLI (gh)",
                        &plan,
                        opts.cwd,
                        &effective_env,
                        stdout,
                    )
                {
                    (gh_installed, gh_connected) =
                        check_pdd_account_non_blocking(&effective_env, &home_str);
                    if gh_installed {
                        let _ = writeln!(stdout, "  ✓ GitHub CLI (gh) installed");
                    } else {
                        let _ = writeln!(
                            stdout,
                            "  ⚠ Could not verify GitHub CLI (gh) after installation."
                        );
                    }
                }
            }
            if !gh_installed {
                next.prereqs
                    .push(prereq_step("gh", privilege, &effective_env));
            }
        }

        // ── Step 2/6 — Prompt Interpreter access (required, not optional) ───
        let _ = writeln!(stdout, "\nStep 2/6 — Prompt Interpreter access");
        if !gh_installed && !gh_connected {
            let _ = writeln!(
                stdout,
                "  ⚠ GitHub CLI (gh) is required to sign in for Prompt Interpreter access."
            );
        } else if !gh_connected {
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
                    if installer.run_attached("gh", &login_args, opts.cwd, &effective_env, stdout) {
                        (_, gh_connected) =
                            check_pdd_account_non_blocking(&effective_env, &home_str);
                        if gh_connected {
                            let _ = writeln!(stdout, "  ✓ Signed in with GitHub CLI (gh).");
                        } else {
                            let _ = writeln!(
                                stdout,
                                "  • GitHub sign-in not detected yet; it is listed under Next."
                            );
                        }
                    } else {
                        let _ = writeln!(
                            stdout,
                            "  • Could not complete `gh auth login`; it is listed under Next."
                        );
                    }
                } else {
                    let _ = writeln!(
                        stdout,
                        "  • Skipped. Run `gh auth login`, then `pdd request-access`, to enable Prompt Interpreter access."
                    );
                }
            } else {
                let _ = writeln!(
                    stdout,
                    "  • Signing in needs you: the GitHub sign-in and the access request are listed under Next."
                );
            }
        } else {
            let _ = writeln!(stdout, "  ✓ GitHub sign-in detected.");
        }

        if !gh_connected {
            next.access = Some(step_request_access());
        } else if let Some(ref mut hook) = check_cloud_access_status {
            match hook(&mut stdin, stdout) {
                CloudAccessStatus::Approved => cloud_access_active = true,
                CloudAccessStatus::Pending | CloudAccessStatus::Offline => {
                    next.access = Some(step_check_approval());
                }
                CloudAccessStatus::Rejected => {
                    next.access = Some(step_update_access_request());
                }
                CloudAccessStatus::Skipped => next.access = Some(step_request_access()),
            }
        } else if let Some(ref mut hook) = hooks.check_cloud_access {
            hook(&mut stdin, stdout);
        } else {
            next.access = Some(step_request_access());
            let _ = writeln!(
                stdout,
                "  • Check or request Prompt Interpreter access with `pdd request-access`."
            );
        }

        // ── Step 3/6 — Coding agent detection & install (BEFORE skills/MCP) ─
        let _ = writeln!(stdout, "\nStep 3/6 — Coding agents");
        detected_agents = detect_installed_agents(&setup_home, &effective_env);
        if detected_agents.is_empty() {
            let _ = writeln!(
                stdout,
                "  • No coding agent CLI found (claude, codex, agy, gemini)."
            );
        } else {
            let _ = writeln!(stdout, "  ✓ Found {}.", agent_names(&detected_agents));
        }
        let picks: Vec<&str> = if !opts.agents.is_empty() {
            opts.agents.to_vec()
        } else if guided_interactive {
            let all_installed = INSTALLABLE_AGENTS
                .iter()
                .all(|(id, _)| detected_agents.contains(id));
            let wants = if detected_agents.is_empty() {
                ask_yes_default(
                    &mut stdin,
                    stdout,
                    "  No coding agent CLI found. Install one now? [Y/n] ",
                )
            } else {
                !all_installed
                    && ask_no_default(&mut stdin, stdout, "  Install another coding agent? [y/N] ")
            };
            if wants {
                pick_agents_menu(&mut stdin, stdout, &detected_agents)
            } else {
                if detected_agents.is_empty() {
                    let _ = writeln!(stdout, "  • Skipped coding agent installation.");
                }
                Vec::new()
            }
        } else {
            if detected_agents.is_empty() {
                let _ = writeln!(
                    stdout,
                    "  • Install one with `pdd setup --yes --agent codex` (or `--agent claude`)."
                );
            }
            Vec::new()
        };
        for id in picks {
            if detected_agents.contains(&id) {
                let _ = writeln!(
                    stdout,
                    "  ✓ {} is already installed.",
                    agent_display_name(id)
                );
                continue;
            }
            install_agent(
                id,
                &mut installer,
                &mut next,
                opts.cwd,
                &setup_home,
                &effective_env,
                stdout,
            );
        }
        let before = detected_agents.len();
        detected_agents = detect_installed_agents(&setup_home, &effective_env);
        if detected_agents.len() != before && !detected_agents.is_empty() {
            let _ = writeln!(stdout, "  ✓ Found {}.", agent_names(&detected_agents));
        }

        // ── Step 4/6 — PDD Cloud accounts (strictly installed providers) ────
        let _ = writeln!(stdout, "\nStep 4/6 — PDD Cloud accounts");
        let installed_providers: Vec<&str> = ["codex", "claude", "agy"]
            .into_iter()
            .filter(|p| detected_agents.contains(p))
            .collect();
        let mut providers_without_account: Vec<String> = installed_providers
            .iter()
            .map(|p| (*p).to_string())
            .collect();
        if !cloud_access_active {
            let _ = writeln!(
                stdout,
                "  • PDD Cloud accounts: available once Prompt Interpreter access is active"
            );
        } else if installed_providers.is_empty() {
            let _ = writeln!(
                stdout,
                "  • No supported coding agent installed yet (codex, claude, agy); skipping PDD Cloud accounts."
            );
        } else if let Some(ref mut hook) = hooks.setup_accounts {
            providers_without_account = hook(true, &installed_providers, &mut stdin, stdout);
        } else {
            let _ = writeln!(
                stdout,
                "  • Connect PDD Cloud accounts anytime with `pdd accounts add --provider <codex|claude|agy>` or `pdd accounts accept <CODE>`."
            );
        }
        next.accounts = account_steps(&installed_providers, |p| {
            !providers_without_account.iter().any(|q| q == p)
        });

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
    if !opts.update {
        let mut targets: Vec<String> = Vec::new();
        if let Some(custom) = opts.skills_dir.map(str::trim).filter(|s| !s.is_empty()) {
            targets.push(show_path(&opts.cwd.join(custom)));
        } else {
            targets.push(show_path(&setup_home.join(".agents/skills")));
            if has_claude_code_install(&setup_home, claude_config_dir.as_deref(), &effective_env) {
                let base = claude_config_dir
                    .clone()
                    .unwrap_or_else(|| setup_home.join(".claude"));
                targets.push(show_path(&base.join("skills")));
            }
            if has_antigravity_install(&setup_home, &effective_env) {
                targets.push(show_path(&setup_home.join(".gemini/skills")));
            }
        }
        let _ = writeln!(
            stdout,
            "  • Installing /pdd and /autopilot skills to {}.",
            targets.join(" and ")
        );
    }
    let mut reported_stale_roots = HashSet::new();
    match setup_skills(&skill_opts) {
        Ok(results) => {
            let mut all_newer_skills: Vec<NewerSkillEntry> = Vec::new();
            for res in &results {
                all_newer_skills.extend(res.newer_skills.iter().cloned());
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
            let skew_warnings = format_cli_skill_skew_warnings(
                &all_newer_skills,
                (!home_str.is_empty()).then_some(home_str.as_str()),
            );
            if !skew_warnings.is_empty() {
                has_newer_skills = true;
                for warning in &skew_warnings {
                    let _ = writeln!(stdout, "{warning}");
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
    let mut notes_skipped = false;
    let mut handled_global_blocks: HashSet<PathBuf> = HashSet::new();
    if !opts.update {
        if let Some(ref mut hook) = hooks.stage_runtime_client {
            if !hook(node_supported, stdout) {
                prestage_failed = true;
            }
        }
        if !detected_agents.is_empty() {
            let names: Vec<&str> = detected_agents
                .iter()
                .map(|a| agent_display_name(a))
                .collect();
            let write = if opts.prompt_space || asker.auto {
                true
            } else if guided_interactive {
                let prompt = format!(
                    "  Start in Prompt Space by default in {}? [Y/n] ",
                    names.join(", ")
                );
                let yes = ask_yes_default(&mut stdin, stdout, &prompt);
                if !yes {
                    let _ = writeln!(
                        stdout,
                        "  • Skipped global Prompt Space default. Turn it on anytime with `pdd setup --prompt-space`, or run `pdd init` inside a repo."
                    );
                }
                yes
            } else {
                let _ = writeln!(
                    stdout,
                    "  • Turn on the Prompt Space default with `pdd setup --prompt-space`."
                );
                false
            };
            notes_skipped = !write;
            if write {
                let outcome = apply_global_prompt_space_default(
                    &setup_home,
                    &effective_env,
                    &detected_agents,
                );
                for path in &outcome.updated_files {
                    handled_global_blocks.insert(canonical_path(path));
                    let _ = writeln!(
                        stdout,
                        "  ✓ Updated Prompt Space instructions in {}.",
                        show_path(path)
                    );
                }
                for path in &outcome.unchanged_files {
                    handled_global_blocks.insert(canonical_path(path));
                    let _ = writeln!(
                        stdout,
                        "  ✓ Prompt Space instructions already current in {}.",
                        show_path(path)
                    );
                }
                for error in outcome.errors {
                    handled_global_blocks.insert(canonical_path(&error.path));
                    let _ = writeln!(
                        stderr,
                        "pdd setup: {}: {}\n  Fix: {}\n  Rerun: pdd setup --prompt-space",
                        error.path.display(),
                        error.reason,
                        error.fix
                    );
                    code = 1;
                }
            }
        }
        if !handle_setup_telemetry(
            guided_interactive,
            gh_connected,
            &setup_home,
            &effective_env,
            &mut stdin,
            stdout,
            stderr,
        ) {
            code = 1;
        }
    }
    // Auto-refresh any remaining already-existing global instruction files whose
    // `<!-- pdd:start -->`...`<!-- pdd:end -->` block is stale, without creating new files
    // and without touching any Git repository file. Skip when strictly newer skills are
    // installed (avoid downgrading newer blocks) or when the user explicitly declined
    // Prompt Space notes interactively in this run.
    let should_auto_refresh_global = !setup_home.as_os_str().is_empty()
        && !has_newer_skills
        && (opts.update || !(guided_interactive && notes_skipped));
    if should_auto_refresh_global {
        let refresh = refresh_existing_global_pdd_blocks(&setup_home, &effective_env);
        for path in &refresh.updated_files {
            if handled_global_blocks.insert(canonical_path(path)) {
                let _ = writeln!(
                    stdout,
                    "  ✓ Updated Prompt Space instructions in {}.",
                    show_path(path)
                );
            }
        }
        let rerun_hint = if opts.update {
            "pdd setup"
        } else {
            "pdd setup --prompt-space"
        };
        for error in refresh.errors {
            if handled_global_blocks.insert(canonical_path(&error.path)) {
                let _ = writeln!(
                    stderr,
                    "pdd setup: {}: {}\n  Fix: {}\n  Rerun: {rerun_hint}",
                    show_path(&error.path),
                    error.reason,
                    error.fix
                );
                code = 1;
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

    // ── Step 6/6 — Ready, or Next with the steps left ───────────────────────
    if !opts.update {
        let mut steps: Vec<NextStep> = Vec::new();
        steps.append(&mut next.prereqs);
        steps.append(&mut next.agents);
        let failed: Vec<&str> = next.failed_agents.iter().map(String::as_str).collect();
        steps.extend(step_install_agents(&detected_agents, &failed));
        if !gh_connected {
            steps.push(step_gh_login());
        }
        if let Some(access) = next.access.take() {
            steps.push(access);
        }
        if mcp_skipped && !opts.interactive && !opts.yes {
            steps.push(NextStep::new("Register PDD MCP tools", "pdd setup --yes"));
        }
        if has_newer_skills {
            steps.push(NextStep::new("Update pdd CLI", "pdd update"));
        }
        if prestage_failed && node_supported {
            steps.push(NextStep::new("Stage the runtime client", "pdd update"));
        }
        steps.append(&mut next.accounts);

        if code == 0 && steps.is_empty() && !notes_skipped {
            let _ = writeln!(stdout, "\nStep 6/6 — Ready!");
            let _ = writeln!(stdout, "{}", start_line(&detected_agents, true));
            let _ = writeln!(
                stdout,
                "  Describe what you want to build — your agent will build and run it live in Prompt Space first."
            );
            let _ = writeln!(
                stdout,
                "  Run `pdd init` inside a repo to share these rules with teammates, or `pdd help` for CLI commands."
            );
            let _ = writeln!(stdout, "Setup complete.");
        } else {
            let _ = writeln!(stdout, "\nStep 6/6 — Next");
            let _ = writeln!(stdout, "{}", start_line(&detected_agents, false));
            if !steps.is_empty() {
                for line in AGENT_GUIDE {
                    let _ = writeln!(stdout, "  {line}");
                }
                let _ = writeln!(stdout, "  Steps left, in order:");
                for line in format_next_steps(&steps) {
                    let _ = writeln!(stdout, "{line}");
                }
            }
            if code != 0 {
                let _ = writeln!(
                    stdout,
                    "  ⚠ Some files could not be written; see the errors above."
                );
            }
            let _ = writeln!(stdout, "  `pdd doctor` checks local setup anytime.");
            if steps.is_empty() && code != 0 {
                let _ = writeln!(stdout, "Setup incomplete: fix the errors above.");
            } else if steps.is_empty() {
                let _ = writeln!(stdout, "Setup incomplete: Prompt Space notes were skipped.");
            } else {
                let _ = writeln!(stdout, "{}", steps_left_line(steps.len()));
            }
        }
    }
    code
}

const TELEMETRY_SETUP_PROMPT: &str =
    "  Share active coding-agent timing stats (never code, prompt text, or file names; recommended: on)? [Y/n] ";

fn format_telemetry_status_line(resolved: &TelemetrySetting) -> String {
    let state = if resolved.enabled { "on" } else { "off" };
    match resolved.source {
        TelemetrySource::Env => format!(
            "  • Coding-agent timing telemetry: {state} (from PDD_TELEMETRY; change anytime with `pdd telemetry on` / `pdd telemetry off`)."
        ),
        TelemetrySource::File => {
            let toggle = if resolved.enabled {
                "`pdd telemetry off`"
            } else {
                "`pdd telemetry on`"
            };
            format!(
                "  • Coding-agent timing telemetry: {state} (from ~/.pdd/telemetry.json; change anytime with {toggle})."
            )
        }
        TelemetrySource::Default => {
            "  • Coding-agent timing telemetry: on (default; active coding-agent timing stats only — change anytime with `pdd telemetry off`)."
                .to_string()
        }
    }
}

fn handle_setup_telemetry<R: BufRead, WOut: Write, WErr: Write>(
    guided_interactive: bool,
    gh_connected: bool,
    home: &Path,
    env: &BTreeMap<String, String>,
    stdin: &mut R,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> bool {
    if home.as_os_str().is_empty() {
        return true;
    }
    let existing = resolve_telemetry_setting_in_home(env, home);
    let env_disabled = existing.env_override && !existing.enabled;
    if !guided_interactive || existing.file_enabled.is_some() || env_disabled {
        let _ = writeln!(stdout, "{}", format_telemetry_status_line(&existing));
        return true;
    }
    match ask_line(stdin, stdout, TELEMETRY_SETUP_PROMPT) {
        None => {
            let _ = writeln!(stdout);
            let _ = writeln!(stdout, "{}", format_telemetry_status_line(&existing));
            true
        }
        Some(raw) => {
            let enabled = matches!(raw.to_ascii_lowercase().as_str(), "" | "y" | "yes");
            // On Enter/`y`, save local preference only (`sync_cloud = false`) so pressing Enter
            // on a second machine never undoes an account-wide PDD Cloud opt-out.
            // Opting out (`n`) is protective and syncs `agent_timing_opt_out: true` when signed in.
            let sync_cloud = !enabled;
            let token = if sync_cloud && gh_connected {
                read_gh_token(env)
            } else {
                None
            };
            match apply_telemetry_preference_with_options(
                enabled,
                env,
                home,
                token.as_deref(),
                true,
                sync_cloud,
            ) {
                Ok(applied) => {
                    if applied.preserved_existing {
                        let _ = writeln!(
                            stdout,
                            "{}",
                            format_telemetry_status_line(&applied.resolved)
                        );
                        return true;
                    }
                    let cloud_note = if applied.cloud.status == "synced" {
                        ", synced to PDD Cloud"
                    } else {
                        ""
                    };
                    let (state, toggle) = if enabled {
                        ("on", "`pdd telemetry off`")
                    } else {
                        ("off", "`pdd telemetry on`")
                    };
                    let _ = writeln!(
                        stdout,
                        "  ✓ Coding-agent timing telemetry: {state} (saved in ~/.pdd/telemetry.json{cloud_note}; change anytime with {toggle})."
                    );
                    if applied.resolved.env_override && applied.resolved.enabled != enabled {
                        let _ = writeln!(
                            stdout,
                            "  • Note: PDD_TELEMETRY env var currently overrides this setting to {} for this shell.",
                            if applied.resolved.enabled { "on" } else { "off" }
                        );
                    }
                    true
                }
                Err(err) => {
                    let _ = writeln!(stderr, "pdd setup: {err}");
                    false
                }
            }
        }
    }
}

/// Steps a person still needs, collected while the wizard runs (Step 6 adds the rest).
#[derive(Default)]
struct NextPlan {
    prereqs: Vec<NextStep>,
    agents: Vec<NextStep>,
    /// Agents whose install failed; their own step replaces the recommended install.
    failed_agents: Vec<String>,
    access: Option<NextStep>,
    accounts: Vec<NextStep>,
}

/// Answers the wizard's install questions: asks on a terminal, or says yes for `--yes`.
struct Asker {
    guided: bool,
    auto: bool,
}

impl Asker {
    fn wants<R: BufRead, W: Write>(&self, stdin: &mut R, stdout: &mut W, question: &str) -> bool {
        self.auto || (self.guided && ask_yes_default(stdin, stdout, question))
    }
}

fn version_suffix(version: Option<&str>) -> String {
    version.map(|v| format!(" {v}")).unwrap_or_default()
}

fn agent_names(agents: &[&str]) -> String {
    agents
        .iter()
        .map(|a| agent_display_name(a))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Step 3 menu: fixed numbers, installed agents marked, several picks per answer.
fn pick_agents_menu<R: BufRead, W: Write>(
    stdin: &mut R,
    stdout: &mut W,
    installed: &[&str],
) -> Vec<&'static str> {
    for (idx, (id, label)) in INSTALLABLE_AGENTS.iter().enumerate() {
        let mark = if installed.contains(id) {
            " (installed)"
        } else {
            ""
        };
        let _ = writeln!(stdout, "    {}) {label}{mark}", idx + 1);
    }
    for _ in 0..3 {
        let Some(raw) = ask_line(
            stdin,
            stdout,
            "  Choose one or more (for example 1,2 or all; Enter skips): ",
        ) else {
            break;
        };
        match parse_agent_picks(&raw) {
            Ok(picks) if picks.is_empty() => break,
            Ok(picks) => return picks,
            Err(token) => {
                let _ = writeln!(
                    stdout,
                    "  ⚠ `{token}` is not a choice. Use numbers 1-{}, names such as codex, or all.",
                    INSTALLABLE_AGENTS.len()
                );
            }
        }
    }
    let _ = writeln!(stdout, "  • Skipped coding agent installation.");
    Vec::new()
}

/// Install one coding agent and record a `Next` step when it is not on `PATH` afterwards.
fn install_agent<WOut: Write>(
    id: &str,
    installer: &mut Installer<'_, '_, WOut>,
    next: &mut NextPlan,
    cwd: &Path,
    home: &Path,
    env: &BTreeMap<String, String>,
    stdout: &mut WOut,
) {
    let label = agent_display_name(id);
    if id == "agy" {
        let _ = writeln!(
            stdout,
            "  • Antigravity has no command-line installer. Download it from {ANTIGRAVITY_URL}"
        );
        next.agents
            .push(NextStep::new("Install Antigravity from", ANTIGRAVITY_URL));
        return;
    }
    if !executable_on_path("npm", env) {
        let _ = writeln!(
            stdout,
            "  ⚠ npm is not on PATH, so {label} cannot be installed yet (npm comes with Node.js >= {MIN_NODE_VERSION_STR})."
        );
        next.agents.push(NextStep::new(
            format!("Install {label} (needs npm)"),
            format!("pdd setup --yes --agent {id}"),
        ));
        next.failed_agents.push(id.to_string());
        return;
    }
    let Some(plan) = installer.agent_plan(id, cwd, env) else {
        return;
    };
    let ran = installer.install(id, label, &plan, cwd, env, stdout);
    if detect_installed_agents(home, env).contains(&id) {
        let _ = writeln!(stdout, "  ✓ {label} installed.");
        return;
    }
    if ran {
        let _ = writeln!(
            stdout,
            "  ⚠ {label} installed, but `{id}` is not on PATH yet."
        );
    }
    next.agents
        .push(install_step(label, &plan, installer.privilege));
    next.failed_agents.push(id.to_string());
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
            agents: &[],
            prompt_space: false,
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
