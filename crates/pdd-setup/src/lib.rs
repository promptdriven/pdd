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
use pdd_infra::fs_safe::read_json_object_quiet;
use pdd_infra::path::display_path;
use pdd_infra::subprocess::{lookup_env_ci, run_direct_command};
use skills::{
    canonical_path, executable_on_path, find_skills, format_cli_skill_skew_warnings,
    is_project_skill_folder, parse_abs_env_path, setup_skills, NewerSkillEntry, RetiredSkillEntry,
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
            "git" => "xcode-select --install  (or: brew install git)",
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
        match tool {
            "git" => "sudo apt install git  (or: sudo dnf install git)",
            "node" => "nvm install 22  (or download Node 22+ from https://nodejs.org)",
            "gh" => "sudo apt install gh  (or https://cli.github.com)",
            _ => "",
        }
    }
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
    /// Step 2: Check PDD Cloud access / offer waitlist when `gh` is signed in.
    pub check_cloud_access: Option<&'a mut dyn FnMut(&mut R, &mut WOut)>,
    /// Step 4: Pre-stage `@promptdriven/runtime-client` (receives `node_supported`; returns `true`
    /// when pre-staging succeeded or was intentionally skipped, `false` on failure).
    pub stage_runtime_client: Option<&'a mut dyn FnMut(bool, &mut WOut) -> bool>,
    /// Step 5: Offer to check/connect PDD Cloud accounts (receives `gh_connected`, `detected_agents`).
    pub setup_accounts: Option<&'a mut dyn FnMut(bool, &[&str], &mut R, &mut WOut)>,
    /// Step 6: Optional interactive repository instruction setup preview/apply.
    pub offer_repo_setup: Option<&'a mut dyn FnMut(&mut R, &mut WOut) -> Result<(), String>>,
}

impl<R, WOut> Default for SetupHooks<'_, R, WOut> {
    fn default() -> Self {
        Self {
            check_cloud_access: None,
            stage_runtime_client: None,
            setup_accounts: None,
            offer_repo_setup: None,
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

    let mut code = 0;
    let mut gh_installed = false;
    let mut gh_connected = false;
    let mut node_supported = false;
    let mut missing_prereqs: Vec<&'static str> = Vec::new();
    let mut cloud_action: Option<&'static str> = None;
    let mut mcp_skipped = false;
    let mut has_newer_skills = false;
    let mut prestage_failed = false;
    let mut no_agent_cli = false;

    if !opts.update {
        // ── Step 1/6 — Prerequisites (git, Node >= 22.16.0, gh) ─────────────
        let _ = writeln!(stdout, "Step 1/6 — Prerequisites");

        match probe_git_on_path(opts.cwd, opts.env) {
            GitProbeStatus::Working { version: Some(ver) } => {
                let _ = writeln!(stdout, "  ✓ git {ver} found");
            }
            GitProbeStatus::Working { version: None } => {
                let _ = writeln!(stdout, "  ✓ git found");
            }
            GitProbeStatus::Broken => {
                missing_prereqs.push("git");
                let _ = writeln!(
                    stdout,
                    "  ⚠ git is on PATH but `git --version` failed (e.g. incomplete Xcode Command Line Tools) — install it: {}",
                    os_install_hint("git")
                );
            }
            GitProbeStatus::Missing => {
                missing_prereqs.push("git");
                let _ = writeln!(
                    stdout,
                    "  ⚠ git is not installed — install it: {}",
                    os_install_hint("git")
                );
            }
        }

        let node_ver = probe_node_version_on_path(opts.cwd, opts.env);
        match node_ver.as_deref() {
            Some(v) if is_supported_node_version(v) => {
                node_supported = true;
                let _ = writeln!(stdout, "  ✓ Node.js v{v} found (>= {MIN_NODE_VERSION_STR})");
            }
            Some(v) => {
                missing_prereqs.push("Node.js >= 22.16.0");
                let _ = writeln!(
                    stdout,
                    "  ⚠ Node.js v{v} is older than {MIN_NODE_VERSION_STR} (needed for hosted pdd test, live runs, and pdd mcp)."
                );
                let _ = writeln!(stdout, "    Upgrade: {}", os_install_hint("node"));
            }
            None => {
                missing_prereqs.push("Node.js >= 22.16.0");
                let _ = writeln!(
                    stdout,
                    "  ⚠ Node.js >= {MIN_NODE_VERSION_STR} is not installed (needed for hosted pdd test, live runs, and pdd mcp)."
                );
                let _ = writeln!(stdout, "    Install: {}", os_install_hint("node"));
            }
        }

        let (installed, connected) = check_pdd_account_non_blocking(opts.env, &home_str);
        gh_installed = installed;
        gh_connected = connected;
        if gh_connected {
            let _ = writeln!(
                stdout,
                "  ✓ GitHub CLI (gh) sign-in detected (for promptdriven.ai)."
            );
        } else if !gh_installed {
            let _ = writeln!(
                stdout,
                "  ⚠ GitHub CLI (gh) is not installed — install it from https://cli.github.com and run `gh auth login` (needed for live previews; continuing setup)."
            );
            let _ = writeln!(stdout, "    Install: {}", os_install_hint("gh"));
        } else if opts.interactive && !opts.yes {
            let _ = writeln!(
                stdout,
                "  ⚠ GitHub CLI (gh) is not signed in (needed for live previews)."
            );
            let _ = write!(stdout, "  Run `gh auth login` now? [Y/n] ");
            let _ = stdout.flush();
            let mut reply = String::new();
            let wants_login = stdin.read_line(&mut reply).ok().is_some_and(|n| {
                n > 0 && matches!(reply.trim().to_ascii_lowercase().as_str(), "" | "y" | "yes")
            });
            if wants_login {
                let status = Command::new("gh")
                    .args(["auth", "login"])
                    .current_dir(opts.cwd)
                    .env_clear()
                    .envs(opts.env)
                    .stdin(Stdio::inherit())
                    .stdout(Stdio::inherit())
                    .stderr(Stdio::inherit())
                    .status();
                match status {
                    Ok(st) if st.success() => {
                        let (_, now_connected) =
                            check_pdd_account_non_blocking(opts.env, &home_str);
                        gh_connected = now_connected;
                        if gh_connected {
                            let _ = writeln!(
                                stdout,
                                "  ✓ GitHub CLI (gh) sign-in detected (for promptdriven.ai)."
                            );
                        } else {
                            let _ = writeln!(
                                stdout,
                                "  • Continuing setup; finish GitHub sign-in anytime with `gh auth login`."
                            );
                        }
                    }
                    _ => {
                        let _ = writeln!(
                            stdout,
                            "  • Could not complete `gh auth login`; continuing setup."
                        );
                    }
                }
            } else {
                let _ = writeln!(
                    stdout,
                    "  • Skipped. Run `gh auth login` anytime later (needed for live previews)."
                );
            }
        } else {
            let _ = writeln!(
                stdout,
                "  ⚠ GitHub CLI (gh) is not signed in — run `gh auth login` (needed for live previews; continuing setup)."
            );
        }

        // ── Step 2/6 — Automatic PDD Cloud access / waitlist (#3914) ────────
        let _ = writeln!(stdout, "\nStep 2/6 — PDD Cloud access");
        if !gh_connected {
            let _ = writeln!(
                stdout,
                "  • Run `gh auth login`, then `pdd request-access` to join the waitlist."
            );
        } else if let Some(ref mut hook) = check_cloud_access_status {
            cloud_action = match hook(&mut stdin, stdout) {
                CloudAccessStatus::Approved => None,
                CloudAccessStatus::Pending => Some("PDD Cloud access (pending review)"),
                CloudAccessStatus::Rejected => Some("PDD Cloud access (not approved)"),
                CloudAccessStatus::Offline => Some("PDD Cloud access (offline)"),
                CloudAccessStatus::Skipped => Some("PDD Cloud access"),
            };
        } else if let Some(ref mut hook) = hooks.check_cloud_access {
            hook(&mut stdin, stdout);
        } else {
            let _ = writeln!(
                stdout,
                "  • Check or join the PDD Cloud waitlist anytime with `pdd request-access`."
            );
        }

        // ── Step 3/6 — Lean /pdd & /autopilot skill installation ────────────
        let _ = writeln!(stdout, "\nStep 3/6 — Agent skills (/pdd & /autopilot)");
    }

    let claude_config_dir = parse_abs_env_path(opts.env, "CLAUDE_CONFIG_DIR");
    let codex_home = parse_abs_env_path(opts.env, "CODEX_HOME");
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
        env: opts.env,
    };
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

    // ── Step 4/6 — Register pdd mcp & pre-stage @promptdriven/runtime-client ─
    if !opts.update {
        let _ = writeln!(stdout, "\nStep 4/6 — MCP tools & runtime client");
    }
    let (pdd_command, pdd_args) =
        resolve_mcp_command_and_args(opts.current_bin, opts.package_root, opts.env);
    let mcp_opts = SetupMcpOptions {
        env: opts.env,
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
    }

    // ── Step 5/6 — Detect AI agents & offer to hook up accounts ─────────────
    if !opts.update {
        let _ = writeln!(stdout, "\nStep 5/6 — AI agents & accounts");
        let mut detected_agents: Vec<&str> = Vec::new();
        for cli in ["claude", "codex", "agy", "gemini"] {
            if executable_on_path(cli, opts.env) {
                detected_agents.push(cli);
            }
        }
        if detected_agents.is_empty() {
            no_agent_cli = true;
            let _ = writeln!(
                stdout,
                "  • No coding agent CLI detected yet (claude, codex, agy). Install one to use /pdd or $pdd:"
            );
            let _ = writeln!(
                stdout,
                "    Claude Code: npm i -g @anthropic-ai/claude-code  |  Codex: npm i -g @openai/codex  |  Antigravity: https://antigravity.google"
            );
        } else {
            let _ = writeln!(
                stdout,
                "  ✓ Detected coding agents: {}",
                detected_agents.join(", ")
            );
        }
        if let Some(ref mut hook) = hooks.setup_accounts {
            hook(gh_connected, &detected_agents, &mut stdin, stdout);
        } else {
            let _ = writeln!(
                stdout,
                "  • Hook up PDD Cloud accounts anytime with `pdd accounts add --provider <claude|codex|agy>` or `pdd accounts accept <CODE>`."
            );
        }
    }

    if !opts.update && !opts.skip_host_warnings {
        let diag_opts = DiagnoseHostOptions {
            package_root: opts.package_root,
            current_bin: opts.current_bin,
            cwd: opts.cwd,
            env: opts.env,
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
                opts.env,
                "setup",
            ) {
                let _ = writeln!(stderr, "{message}");
            }
        }
    }

    // ── Step 6/6 — Repository setup (optional) & crystal-clear finish screen ─
    if !opts.update {
        if let Some(ref mut hook) = hooks.offer_repo_setup {
            if let Err(err) = hook(&mut stdin, stdout) {
                let _ = writeln!(stderr, "pdd setup: {err}");
                code = 1;
            }
        }
    }

    if !opts.update {
        let mut action_items = missing_prereqs.clone();
        if !gh_connected {
            if !gh_installed {
                action_items.push("GitHub CLI (gh)");
            } else {
                action_items.push("GitHub CLI (gh) sign-in");
            }
        }
        if let Some(reason) = cloud_action {
            action_items.push(reason);
        }
        if mcp_skipped {
            action_items.push("MCP registration");
        }
        if has_newer_skills {
            action_items.push("CLI upgrade (`pdd upgrade`)");
        }
        if prestage_failed {
            action_items.push("@promptdriven/runtime-client pre-staging");
        }
        if no_agent_cli {
            action_items.push("coding agent CLI");
        }
        let needs_action = !action_items.is_empty();
        if code == 0 && !needs_action {
            let _ = writeln!(stdout, "\nStep 6/6 — Ready! Two ways to work with PDD:\n");
        } else if code == 0 {
            let detail = action_items.join(", ");
            let _ = writeln!(
                stdout,
                "\nStep 6/6 — Setup complete — Needs action ({detail}). Two ways to work with PDD once fixed:\n"
            );
        } else {
            let detail = if action_items.is_empty() {
                "see errors above".to_string()
            } else {
                action_items.join(", ")
            };
            let _ = writeln!(
                stdout,
                "\nStep 6/6 — Setup incomplete (action needed: {detail}). Two ways to work with PDD once fixed:\n"
            );
        }
        let _ = writeln!(stdout, "  1. Via CLI commands:");
        let _ = writeln!(
            stdout,
            "       pdd init                              Set up repo instructions"
        );
        let _ = writeln!(
            stdout,
            "       pdd draw                              Render prompt diagrams (.prompt.svg)"
        );
        let _ = writeln!(
            stdout,
            "       pdd lint                              Check prompts, Stories & SVGs offline"
        );
        let _ = writeln!(
            stdout,
            "       pdd test                              Run Story tests on the Prompt Interpreter"
        );
        let _ = writeln!(
            stdout,
            "       pdd run <PROMPT.md|STORY|.>           Run prompts live on the Prompt Interpreter\n"
        );
        let _ = writeln!(stdout, "  2. Via coding agents:");
        let _ = writeln!(
            stdout,
            "       pdd claude  /  pdd codex  /  pdd agy  Launch an agent with PDD Cloud accounts"
        );
        let _ = writeln!(
            stdout,
            "       • /pdd (or $pdd in Codex)             Interactive prompt-driven building"
        );
        let _ = writeln!(
            stdout,
            "       • /autopilot (or $autopilot in Codex) Autonomous GitHub issue-to-PR workflow\n"
        );
        if code == 0 && !needs_action {
            let _ = writeln!(
                stdout,
                "Done! Run `pdd doctor` anytime to verify your setup."
            );
        } else if code == 0 {
            let _ = writeln!(
                stdout,
                "Done! Fix the items above, then run `pdd doctor` to verify your setup."
            );
        } else {
            let _ = writeln!(
                stdout,
                "Fix the items above, then run `pdd doctor` to verify your setup."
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
