pub mod doctor;
pub mod install;
pub mod mcp;
pub mod project;
pub mod release;
pub mod skills;

use doctor::has_gh_hosts_config;
use install::path_diag::{format_host_install_warnings, path_diagnostic, DiagnoseHostOptions};
use mcp::{setup_agent_mcp, SetupMcpOptions};
use pdd_infra::fs_safe::read_json_object_quiet;
use pdd_infra::path::display_path;
use pdd_infra::subprocess::run_direct_command;
use skills::{
    executable_on_path, find_skills, setup_skills, RetiredSkillEntry, SetupSkillsOptions,
    StaleSkillEntry, BUNDLED_VERSION,
};
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};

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

fn canonical_folder(folder: &Path) -> PathBuf {
    fs::canonicalize(folder).unwrap_or_else(|_| folder.to_path_buf())
}

fn is_project_folder(folder: &Path, scope: Option<&str>, cwd: &Path, home: &Path) -> bool {
    if scope == Some("project") {
        return true;
    }
    if scope == Some("user") {
        return false;
    }
    if !home.as_os_str().is_empty() && canonical_folder(cwd) == canonical_folder(home) {
        return false;
    }
    [
        cwd.join(".agents/skills"),
        cwd.join(".codex/skills"),
        cwd.join(".claude/skills"),
    ]
    .iter()
    .any(|p| p == folder)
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
        "Retired PDD skills remain in {} (pdd {version} ships only pdd): {names}. {action}",
        folder.display()
    )
}

pub struct RunSetupOptions<'a> {
    pub package_root: Option<&'a Path>,
    pub current_bin: Option<&'a Path>,
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub yes: bool,
    pub upgrade: bool,
    pub interactive: bool,
    pub skills_dir: Option<&'a str>,
    pub skip_host_warnings: bool,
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
    let setup_home = opts
        .env
        .get("HOME")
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
    if !opts.upgrade {
        let (gh_installed, gh_connected) = check_pdd_account_non_blocking(opts.env, &home_str);
        if gh_connected {
            let _ = writeln!(
                stdout,
                "GitHub CLI (gh) sign-in detected (for promptdriven.ai)."
            );
        } else if !gh_installed {
            let _ = writeln!(
                stdout,
                "GitHub CLI (gh) is not installed — install it from https://cli.github.com and run `gh auth login` (needed for live previews; continuing setup)."
            );
        } else {
            let _ = writeln!(
                stdout,
                "GitHub CLI (gh) is not signed in — run `gh auth login` (needed for live previews; continuing setup)."
            );
        }
    }

    let claude_config_dir = opts
        .env
        .get("CLAUDE_CONFIG_DIR")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from);
    let codex_home = opts
        .env
        .get("CODEX_HOME")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from);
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
                    if !opts.upgrade {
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
                    reported_stale_roots.insert(canonical_folder(found));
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
                    if !opts.upgrade {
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
                if let Some(ref err) = res.error {
                    let _ = writeln!(
                        stderr,
                        "pdd setup: the PDD skills could not be installed in {} ({err}).",
                        res.root.display()
                    );
                    code = 1;
                }
            }
            if opts.upgrade && opts.skills_dir.is_none() {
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
                        let key = canonical_folder(folder);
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

    let pdd_exe = opts
        .current_bin
        .map(|p| p.to_string_lossy().into_owned())
        .or_else(|| {
            std::env::current_exe()
                .ok()
                .map(|p| p.to_string_lossy().into_owned())
        })
        .unwrap_or_else(|| "pdd".to_string());
    let mcp_opts = SetupMcpOptions {
        env: opts.env,
        pdd_command: pdd_exe,
        pdd_args: vec!["mcp".to_string()],
        interactive: opts.interactive,
        yes: opts.yes,
        upgrade_only: opts.upgrade,
    };
    if setup_agent_mcp(&mcp_opts, stdin, &mut *stdout, &mut *stderr) != 0 {
        code = 1;
    }

    if !opts.upgrade && !opts.skip_host_warnings {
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

    if code == 0 && !opts.upgrade {
        let _ = writeln!(
            stdout,
            "Done! Start a new chat in any repo and type /pdd (Claude Code, Antigravity, or Gemini) or $pdd (Codex)."
        );
    }
    code
}
