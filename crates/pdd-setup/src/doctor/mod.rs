// Prompt: prompts/cli/doctor.prompt.md

mod checks;
mod cloud;
mod instructions;

pub use checks::{
    DoctorFinding, DoctorMcpAgent, DoctorMcpCheck, DoctorSkillRoot, DoctorSkillsCheck,
    DoctorStaleSkill,
};
pub use cloud::{
    check_cloud_access_health, check_cloud_access_health_with_hooks, inspect_hosts_file_readonly,
    parse_hosts_overrides, resolve_hosts_file_path, resolve_hosts_file_path_for_platform,
    CloudProbeFn, DoctorCloudAccessCheck, DoctorCloudReachability, DoctorHostsOverride,
    DoctorHostsOverrideEntry,
};
pub use pdd_infra::http::CloudProbeOutcome;

/// Deterministic reachable probe callback for offline unit and integration tests.
pub fn offline_reachable_cloud_probe(_url: &str, _timeout_ms: u64) -> CloudProbeOutcome {
    CloudProbeOutcome::Reachable { status: 200 }
}

/// Empty-path hosts override for offline tests so they never read the host machine's `/etc/hosts`.
pub fn offline_no_hosts_override() -> Option<(&'static Path, Option<&'static str>)> {
    Some((Path::new(""), Some("/etc/hosts")))
}
pub use instructions::{DoctorInstructionFile, DoctorInstructionsCheck};

use crate::guided::{
    account_steps, detect_installed_agents, detect_privilege, format_next_steps, prereq_step,
    step_gh_login, step_install_agents, step_request_access, steps_left_line, NextStep,
    AGENT_GUIDE,
};
use crate::install::path_diag::{
    clean_diag_text, diagnose_host_installs, resolve_safe_home, shorten_home_path,
    CurrentInstallInfo, DiagnoseHostOptions, HostInstallRecord, LoginShellProbe, PathSelectedInfo,
    ProbeSpawnFn, UnscopedNpmInfo,
};
use crate::skills::{executable_on_path, find_executable_on_path};
use checks::{check_mcp_health, check_skills_health, parse_semver};
use cloud::providers_with_local_account;
use instructions::{check_instructions_health, format_instructions_section};
use pdd_core::live_local::{
    load_repo_live_local_declarations, probe_host_readiness_readonly, LiveLocalChecklist,
};
use pdd_infra::cli_version::{check_repo_cli_version, current_cli_version};
use pdd_infra::git::git_root;
use pdd_infra::subprocess::{run_direct_command, ExecResult};
use regex::Regex;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const DEFAULT_TIMEOUT_MS: u64 = 1500;
const RUNTIME_CLIENT_PACKAGE_NAME: &str = "@promptdriven/runtime-client";
pub const MIN_NODE_VERSION: [u64; 3] = [22, 16, 0];
pub const MIN_NODE_VERSION_STR: &str = "22.16.0";
const LEGACY_AUTO_BEGIN: &str = "# >>> pdd accounts auto >>>";
const LEGACY_AUTO_END: &str = "# <<< pdd accounts auto <<<";

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GitProbeStatus {
    Missing,
    Broken,
    Working { version: Option<String> },
}

pub fn is_supported_node_version(version: &str) -> bool {
    parse_semver(version).is_some_and(|v| v >= MIN_NODE_VERSION)
}

pub fn probe_node_version_on_path(cwd: &Path, env: &BTreeMap<String, String>) -> Option<String> {
    probe_node_version(cwd, env, &default_spawn, DEFAULT_TIMEOUT_MS)
}

pub fn probe_git_on_path(cwd: &Path, env: &BTreeMap<String, String>) -> GitProbeStatus {
    probe_git(cwd, env, &default_spawn, DEFAULT_TIMEOUT_MS, false)
}

fn os_git_install_hint(env: &BTreeMap<String, String>) -> String {
    prereq_step("git", detect_privilege(env), env).command
}

fn has_legacy_auto_switch_block(text: &str) -> bool {
    let mut in_block = false;
    for line in text.split_inclusive('\n') {
        let trimmed = line.trim();
        if !in_block {
            if trimmed == LEGACY_AUTO_BEGIN {
                in_block = true;
            }
        } else if trimmed == LEGACY_AUTO_END {
            return true;
        }
    }
    false
}

fn find_legacy_shell_blocks(env: &BTreeMap<String, String>, home: &str) -> Vec<PathBuf> {
    if home.is_empty() {
        return Vec::new();
    }
    let home_path = Path::new(home);
    let xdg_config = env
        .get("XDG_CONFIG_HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| home_path.join(".config"));
    let candidates = [
        home_path.join(".zshrc"),
        home_path.join(".bashrc"),
        xdg_config.join("fish").join("config.fish"),
    ];
    candidates
        .into_iter()
        .filter(|p| {
            std::fs::read_to_string(p)
                .map(|text| has_legacy_auto_switch_block(&text))
                .unwrap_or(false)
        })
        .collect()
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorGhCheck {
    pub status: String,
    pub installed: bool,
    pub authenticated: bool,
    pub method: String,
    pub advisory: Option<String>,
    pub remediation: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorRuntimeCheck {
    pub status: String,
    pub runtime_engine: String,
    pub pdd_version: Option<String>,
    pub node_version: Option<String>,
    pub install_kind: String,
    pub current_bin: String,
    pub package_root: String,
    pub remediation: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorVersionPinCheck {
    pub status: String,
    pub running_version: Option<String>,
    pub cli_version: Option<String>,
    pub min_cli_version: Option<String>,
    pub version_drift: bool,
    pub message: Option<String>,
    pub remediation: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorInstallsCheck {
    pub status: String,
    pub current: CurrentInstallInfo,
    pub installs: Vec<HostInstallRecord>,
    pub duplicates: Vec<HostInstallRecord>,
    pub path_selected: Option<PathSelectedInfo>,
    pub shadowed_on_path: bool,
    pub unscoped_npm: UnscopedNpmInfo,
    pub login_shells: Vec<LoginShellProbe>,
    pub shell_splits: Vec<LoginShellProbe>,
    pub remediations: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorGitCheck {
    pub status: String,
    pub installed: bool,
    pub working: bool,
    pub version: Option<String>,
    pub advisory: Option<String>,
    pub remediation: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorRuntimeClientCheck {
    pub status: String,
    pub installed: bool,
    pub source: Option<String>,
    pub version: Option<String>,
    pub path: Option<String>,
    pub advisory: Option<String>,
    pub remediation: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorChecks {
    pub runtime: DoctorRuntimeCheck,
    pub git: DoctorGitCheck,
    pub runtime_client: DoctorRuntimeClientCheck,
    pub version_pin: DoctorVersionPinCheck,
    pub installs: DoctorInstallsCheck,
    pub skills: DoctorSkillsCheck,
    pub mcp: DoctorMcpCheck,
    pub instructions: DoctorInstructionsCheck,
    pub gh: DoctorGhCheck,
    pub cloud_access: DoctorCloudAccessCheck,
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorSummary {
    pub issues: usize,
    pub advisories: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorReport {
    pub schema_version: String,
    pub runtime_engine: String,
    pub ok: bool,
    pub exit_code: i32,
    pub summary: DoctorSummary,
    pub checks: DoctorChecks,
    pub findings: Vec<DoctorFinding>,
    pub remediations: Vec<String>,
    /// Steps a person still needs, in the same order and words as the `pdd setup` `Next` block.
    pub next_steps: Vec<NextStep>,
    /// Local proof readiness checklist when the repository declares `needs`, `runtime_parts`, or `proof_clauses`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub checklist: Option<LiveLocalChecklist>,
}

pub(crate) fn has_gh_hosts_config(env: &BTreeMap<String, String>, home: &str) -> bool {
    let mut dirs = Vec::new();
    if let Some(d) = env
        .get("GH_CONFIG_DIR")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        dirs.push(PathBuf::from(d));
    } else if let Some(d) = env
        .get("XDG_CONFIG_HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        dirs.push(Path::new(d).join("gh"));
    } else if !home.is_empty() {
        dirs.push(Path::new(home).join(".config/gh"));
    }
    dirs.iter().any(|d| d.join("hosts.yml").exists())
}

fn default_spawn(
    program: &str,
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: u64,
) -> ExecResult {
    run_direct_command(program, args, cwd, env, timeout_ms)
}

fn check_gh_health(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    home: &str,
    spawn_fn: ProbeSpawnFn<'_>,
    timeout_ms: u64,
) -> (DoctorGhCheck, Vec<DoctorFinding>) {
    if env.get("GH_TOKEN").is_some_and(|s| !s.trim().is_empty())
        || env
            .get("GITHUB_TOKEN")
            .is_some_and(|s| !s.trim().is_empty())
    {
        return (
            DoctorGhCheck {
                status: "ok".to_string(),
                installed: true,
                authenticated: true,
                method: "env-token".to_string(),
                advisory: None,
                remediation: None,
            },
            Vec::new(),
        );
    }
    if !executable_on_path("gh", env) {
        let advisory =
            "gh CLI not installed (needed for Prompt Interpreter access: pdd test, pdd <PROMPT.md|STORY>)";
        let remediation = "Install GitHub CLI (https://cli.github.com) and run: gh auth login";
        return (
            DoctorGhCheck {
                status: "advisory".to_string(),
                installed: false,
                authenticated: false,
                method: "missing".to_string(),
                advisory: Some(advisory.to_string()),
                remediation: Some(remediation.to_string()),
            },
            vec![DoctorFinding {
                check: "gh".to_string(),
                severity: "advisory".to_string(),
                code: "gh-missing".to_string(),
                message: advisory.to_string(),
                path: None,
                remediation: Some(remediation.to_string()),
            }],
        );
    }
    if !has_gh_hosts_config(env, home) {
        let advisory =
            "not signed in (needed for Prompt Interpreter access: pdd test, pdd <PROMPT.md|STORY>)";
        return (
            DoctorGhCheck {
                status: "advisory".to_string(),
                installed: true,
                authenticated: false,
                method: "signed-out".to_string(),
                advisory: Some(advisory.to_string()),
                remediation: Some("gh auth login".to_string()),
            },
            vec![DoctorFinding {
                check: "gh".to_string(),
                severity: "advisory".to_string(),
                code: "gh-signed-out".to_string(),
                message: advisory.to_string(),
                path: None,
                remediation: Some("gh auth login".to_string()),
            }],
        );
    }

    let mut child_env = env.clone();
    if !home.is_empty() {
        child_env.insert("HOME".to_string(), home.to_string());
    }
    child_env.insert("GH_NO_UPDATE_NOTIFIER".to_string(), "1".to_string());
    let args = vec!["auth".to_string(), "token".to_string()];
    let reply = spawn_fn("gh", &args, cwd, &child_env, timeout_ms);
    if reply.timed_out() || matches!(reply.signal(), Some("SIGTERM" | "SIGKILL")) {
        let advisory = "gh auth check timed out";
        return (
            DoctorGhCheck {
                status: "advisory".to_string(),
                installed: true,
                authenticated: false,
                method: "timeout".to_string(),
                advisory: Some(advisory.to_string()),
                remediation: Some("gh auth status".to_string()),
            },
            vec![DoctorFinding {
                check: "gh".to_string(),
                severity: "advisory".to_string(),
                code: "gh-timeout".to_string(),
                message: advisory.to_string(),
                path: None,
                remediation: Some("gh auth status".to_string()),
            }],
        );
    }
    if reply.spawn_error().is_none()
        && reply.exit_code() == Some(0)
        && !reply.stdout().trim().is_empty()
    {
        return (
            DoctorGhCheck {
                status: "ok".to_string(),
                installed: true,
                authenticated: true,
                method: "gh-auth".to_string(),
                advisory: None,
                remediation: None,
            },
            Vec::new(),
        );
    }

    let advisory =
        "not signed in (needed for Prompt Interpreter access: pdd test, pdd <PROMPT.md|STORY>)";
    (
        DoctorGhCheck {
            status: "advisory".to_string(),
            installed: true,
            authenticated: false,
            method: "signed-out".to_string(),
            advisory: Some(advisory.to_string()),
            remediation: Some("gh auth login".to_string()),
        },
        vec![DoctorFinding {
            check: "gh".to_string(),
            severity: "advisory".to_string(),
            code: "gh-signed-out".to_string(),
            message: advisory.to_string(),
            path: None,
            remediation: Some("gh auth login".to_string()),
        }],
    )
}

pub struct DoctorOptions<'a> {
    pub package_root: Option<&'a Path>,
    pub current_bin: Option<&'a Path>,
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub home: Option<&'a Path>,
    pub json: bool,
    pub check_login_shells: bool,
    pub probe_timeout_ms: Option<u64>,
    pub node_version: Option<&'a str>,
    pub system_roots: Option<&'a [PathBuf]>,
    pub login_shells: Option<&'a [String]>,
    pub uid_override: Option<Option<u32>>,
    pub spawn_override: Option<ProbeSpawnFn<'a>>,
    pub hosts_override_path: Option<(&'a Path, Option<&'a str>)>,
    pub cloud_probe_override: Option<CloudProbeFn<'a>>,
}

fn probe_node_version(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    spawn_fn: ProbeSpawnFn<'_>,
    timeout_ms: u64,
) -> Option<String> {
    if !executable_on_path("node", env) {
        return None;
    }
    let args = vec!["--version".to_string()];
    let reply = spawn_fn("node", &args, cwd, env, timeout_ms);
    if reply.timed_out()
        || reply.spawn_error().is_some()
        || reply.signal().is_some()
        || reply.exit_code() != Some(0)
    {
        return None;
    }
    let first = reply.stdout().lines().next().unwrap_or("").trim();
    let stripped = first.trim_start_matches(['v', 'V']);
    parse_semver(stripped).map(|_| stripped.to_string())
}

fn probe_git(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    spawn_fn: ProbeSpawnFn<'_>,
    timeout_ms: u64,
    use_bare_name: bool,
) -> GitProbeStatus {
    let Some(git_bin) = find_executable_on_path("git", env) else {
        return GitProbeStatus::Missing;
    };
    let program = if use_bare_name {
        "git".to_string()
    } else {
        git_bin.to_string_lossy().into_owned()
    };
    let args = vec!["--version".to_string()];
    let reply = spawn_fn(&program, &args, cwd, env, timeout_ms);
    if reply.timed_out()
        || reply.spawn_error().is_some()
        || reply.signal().is_some()
        || reply.exit_code() != Some(0)
    {
        return GitProbeStatus::Broken;
    }
    let first = reply.stdout().lines().next().unwrap_or("").trim();
    let version = first
        .strip_prefix("git version ")
        .or_else(|| first.strip_prefix("Git version "))
        .and_then(|rest| rest.split_whitespace().next())
        .filter(|s| !s.is_empty())
        .map(String::from);
    GitProbeStatus::Working { version }
}

fn check_git_health(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    spawn_fn: ProbeSpawnFn<'_>,
    timeout_ms: u64,
    has_spawn_override: bool,
) -> (DoctorGitCheck, Vec<DoctorFinding>) {
    let rem = os_git_install_hint(env);
    match probe_git(cwd, env, spawn_fn, timeout_ms, has_spawn_override) {
        GitProbeStatus::Working { version } => (
            DoctorGitCheck {
                status: "ok".to_string(),
                installed: true,
                working: true,
                version,
                advisory: None,
                remediation: None,
            },
            Vec::new(),
        ),
        GitProbeStatus::Broken => {
            let msg = "git is on PATH but `git --version` failed (install Git or finish macOS Xcode Command Line Tools)";
            (
                DoctorGitCheck {
                    status: "warn".to_string(),
                    installed: true,
                    working: false,
                    version: None,
                    advisory: None,
                    remediation: Some(rem.to_string()),
                },
                vec![DoctorFinding {
                    check: "git".to_string(),
                    severity: "warn".to_string(),
                    code: "git-broken".to_string(),
                    message: msg.to_string(),
                    path: None,
                    remediation: Some(rem.to_string()),
                }],
            )
        }
        GitProbeStatus::Missing => {
            let advisory = "git not found on PATH";
            (
                DoctorGitCheck {
                    status: "advisory".to_string(),
                    installed: false,
                    working: false,
                    version: None,
                    advisory: Some(advisory.to_string()),
                    remediation: Some(rem.to_string()),
                },
                vec![DoctorFinding {
                    check: "git".to_string(),
                    severity: "advisory".to_string(),
                    code: "git-missing".to_string(),
                    message: advisory.to_string(),
                    path: None,
                    remediation: Some(rem.to_string()),
                }],
            )
        }
    }
}

fn validate_runtime_client_pkg(dir: &Path) -> Option<(PathBuf, String)> {
    let pkg_json = dir.join("package.json");
    let index_mjs = dir.join("src").join("index.mjs");
    let runtime_index = dir.join("src").join("runtime").join("index.mjs");
    if !pkg_json.is_file() || !index_mjs.is_file() || !runtime_index.is_file() {
        return None;
    }
    let raw = fs::read_to_string(&pkg_json).ok()?;
    let val: Value = serde_json::from_str(&raw).ok()?;
    if val.get("name").and_then(Value::as_str) != Some(RUNTIME_CLIENT_PACKAGE_NAME) {
        return None;
    }
    let version = val
        .get("version")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|v| parse_semver(v).is_some())?;
    let canon = fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
    Some((canon, version.to_string()))
}

fn check_runtime_client_health(
    opts: &DoctorOptions<'_>,
    home: &str,
) -> (DoctorRuntimeClientCheck, Vec<DoctorFinding>) {
    if let Some(explicit) = opts
        .env
        .get("PDD_RUNTIME_CLIENT_PATH")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        let cand = PathBuf::from(explicit);
        if let Some((dir, version)) = validate_runtime_client_pkg(&cand) {
            return (
                DoctorRuntimeClientCheck {
                    status: "ok".to_string(),
                    installed: true,
                    source: Some("env".to_string()),
                    version: Some(version),
                    path: Some(dir.to_string_lossy().into_owned()),
                    advisory: None,
                    remediation: None,
                },
                Vec::new(),
            );
        }
        let msg = format!(
            "PDD_RUNTIME_CLIENT_PATH \"{}\" is not a valid {RUNTIME_CLIENT_PACKAGE_NAME} package",
            clean_diag_text(&shorten_home_path(explicit, Some(home)))
        );
        let rem =
            "Unset PDD_RUNTIME_CLIENT_PATH or point it to a valid @promptdriven/runtime-client package";
        return (
            DoctorRuntimeClientCheck {
                status: "warn".to_string(),
                installed: false,
                source: Some("env".to_string()),
                version: None,
                path: Some(explicit.to_string()),
                advisory: None,
                remediation: Some(rem.to_string()),
            },
            vec![DoctorFinding {
                check: "runtime_client".to_string(),
                severity: "warn".to_string(),
                code: "runtime-client-override-invalid".to_string(),
                message: msg,
                path: Some(explicit.to_string()),
                remediation: Some(rem.to_string()),
            }],
        );
    }

    let managed_base = opts
        .env
        .get("PDD_RUNTIME_CLIENT_HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(|| (!home.is_empty()).then(|| Path::new(home).join(".pdd/runtime-client")));
    if let Some(base) = managed_base {
        for cand in [
            base.join("current/node_modules/@promptdriven/runtime-client"),
            base.join("current"),
        ] {
            if let Some((dir, version)) = validate_runtime_client_pkg(&cand) {
                return (
                    DoctorRuntimeClientCheck {
                        status: "ok".to_string(),
                        installed: true,
                        source: Some("managed".to_string()),
                        version: Some(version),
                        path: Some(dir.to_string_lossy().into_owned()),
                        advisory: None,
                        remediation: None,
                    },
                    Vec::new(),
                );
            }
        }
    }

    let mut roots: Vec<PathBuf> = Vec::new();
    if let Some(root) = opts.package_root {
        roots.push(root.to_path_buf());
    }
    if let Some(env_root) = opts
        .env
        .get("PDD_PACKAGE_ROOT")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        roots.push(PathBuf::from(env_root));
    }
    if let Some(exe) = opts.current_bin {
        let canon = fs::canonicalize(exe).unwrap_or_else(|_| exe.to_path_buf());
        for anc in canon.ancestors().skip(1).take(6) {
            roots.push(anc.to_path_buf());
        }
    }
    for root in roots {
        for (source, cand) in [
            ("vendor", root.join("runtime-jit/vendor/runtime-client")),
            (
                "package",
                root.join("node_modules/@promptdriven/runtime-client"),
            ),
        ] {
            if let Some((dir, version)) = validate_runtime_client_pkg(&cand) {
                return (
                    DoctorRuntimeClientCheck {
                        status: "ok".to_string(),
                        installed: true,
                        source: Some(source.to_string()),
                        version: Some(version),
                        path: Some(dir.to_string_lossy().into_owned()),
                        advisory: None,
                        remediation: None,
                    },
                    Vec::new(),
                );
            }
        }
    }

    let advisory =
        "@promptdriven/runtime-client cache not staged yet (stages on first hosted run, or run `pdd setup`)";
    let rem = "pdd setup";
    (
        DoctorRuntimeClientCheck {
            status: "advisory".to_string(),
            installed: false,
            source: None,
            version: None,
            path: None,
            advisory: Some(advisory.to_string()),
            remediation: Some(rem.to_string()),
        },
        vec![DoctorFinding {
            check: "runtime_client".to_string(),
            severity: "advisory".to_string(),
            code: "runtime-client-not-staged".to_string(),
            message: advisory.to_string(),
            path: None,
            remediation: Some(rem.to_string()),
        }],
    )
}

pub fn collect_doctor_report(opts: &DoctorOptions<'_>) -> DoctorReport {
    let home = resolve_safe_home(opts.home, opts.env);
    let timeout = opts
        .probe_timeout_ms
        .unwrap_or(DEFAULT_TIMEOUT_MS)
        .clamp(100, 5000);
    let spawn_fn: ProbeSpawnFn<'_> = opts.spawn_override.unwrap_or(&default_spawn);

    let diag_opts = DiagnoseHostOptions {
        package_root: opts.package_root,
        current_bin: opts.current_bin,
        cwd: opts.cwd,
        env: opts.env,
        home: (!home.is_empty()).then(|| Path::new(home.as_str())),
        check_login_shells: opts.check_login_shells,
        probe_timeout_ms: Some(timeout),
        max_version_dirs: None,
        max_probes: None,
        system_roots: opts.system_roots,
        login_shells: opts.login_shells,
        uid_override: opts.uid_override,
        spawn_override: opts.spawn_override,
    };
    let install_diag = diagnose_host_installs(&diag_opts);
    let mut findings = Vec::new();

    // A PyPI wheel runs the same native binary.
    let is_native = matches!(install_diag.current.kind.as_str(), "native-binary" | "pypi");
    // Offline CLI commands run natively, while hosted `pdd test`, live runs, and `pdd mcp`
    // delegate through `@promptdriven/runtime-client`, which requires Node.js >= 22.16.0.
    let node_version = match opts.node_version {
        Some(v) => {
            let trimmed = v.trim().trim_start_matches(['v', 'V']);
            (!trimmed.is_empty()).then(|| trimmed.to_string())
        }
        None => probe_node_version(opts.cwd, opts.env, spawn_fn, timeout),
    };
    let node_supported = node_version
        .as_deref()
        .is_some_and(is_supported_node_version);
    let pdd_version = install_diag.current.version.clone();
    let mut runtime_remediation = if pdd_version.is_none() {
        Some(if is_native {
            "Reinstall the native pdd binary from https://github.com/promptdriven/pdd/releases and run: pdd setup".to_string()
        } else {
            "npm install -g @promptdriven/pdd && pdd setup".to_string()
        })
    } else {
        None
    };

    if pdd_version.is_none() {
        findings.push(DoctorFinding {
            check: "runtime".to_string(),
            severity: "error".to_string(),
            code: "cli-version-unreadable".to_string(),
            message: format!(
                "Could not read pdd package version at {}",
                clean_diag_text(&shorten_home_path(
                    &install_diag.current.package_root,
                    Some(&home)
                ))
            ),
            path: Some(install_diag.current.package_root.clone()),
            remediation: runtime_remediation.clone(),
        });
    }

    if !node_supported {
        let (code, message, rem) = match node_version.as_deref() {
            Some(ver) => (
                "node-too-old",
                format!(
                    "Node.js v{ver} is older than required >= {MIN_NODE_VERSION_STR} (needed for hosted pdd test, live runs, and pdd mcp)"
                ),
                format!(
                    "Upgrade Node.js to {MIN_NODE_VERSION_STR} or newer (https://nodejs.org)"
                ),
            ),
            None => (
                "node-missing",
                format!(
                    "Node.js >= {MIN_NODE_VERSION_STR} not found on PATH (needed for hosted pdd test, live runs, and pdd mcp)"
                ),
                format!(
                    "Install Node.js {MIN_NODE_VERSION_STR} or newer (https://nodejs.org)"
                ),
            ),
        };
        if runtime_remediation.is_none() {
            runtime_remediation = Some(rem.clone());
        }
        findings.push(DoctorFinding {
            check: "runtime".to_string(),
            severity: "warn".to_string(),
            code: code.to_string(),
            message,
            path: None,
            remediation: Some(rem),
        });
    }

    let runtime_status = if pdd_version.is_none() {
        "error"
    } else if !node_supported {
        "warn"
    } else {
        "ok"
    };

    let runtime_check = DoctorRuntimeCheck {
        status: runtime_status.to_string(),
        runtime_engine: "rust".to_string(),
        pdd_version: pdd_version.clone(),
        node_version,
        install_kind: install_diag.current.kind.clone(),
        current_bin: install_diag.current.path.clone(),
        package_root: install_diag.current.package_root.clone(),
        remediation: runtime_remediation,
    };

    let version_pin_raw = check_repo_cli_version(
        opts.cwd,
        pdd_version.as_deref().unwrap_or(current_cli_version()),
    );
    let version_pin_status = if version_pin_raw.is_drift() || version_pin_raw.is_invalid() {
        "warn"
    } else {
        "ok"
    };
    if version_pin_raw.is_drift() || version_pin_raw.is_invalid() {
        let code = if version_pin_raw.is_drift() {
            "cli-version-drift"
        } else {
            "invalid-cli-version-constraint"
        };
        findings.push(DoctorFinding {
            check: "version_pin".to_string(),
            severity: "warn".to_string(),
            code: code.to_string(),
            message: version_pin_raw
                .message
                .clone()
                .unwrap_or_else(|| "pdd.json CLI version constraint check failed".to_string()),
            path: version_pin_raw.config_path.clone(),
            remediation: version_pin_raw.remediation.clone(),
        });
    }
    let version_pin_check = DoctorVersionPinCheck {
        status: version_pin_status.to_string(),
        running_version: pdd_version
            .clone()
            .or(Some(version_pin_raw.running_version)),
        cli_version: version_pin_raw.cli_version,
        min_cli_version: version_pin_raw.min_cli_version,
        version_drift: version_pin_raw.drifted,
        message: version_pin_raw.message,
        remediation: version_pin_raw.remediation,
    };

    let mut install_rems = Vec::new();
    let mut inst_seen = HashSet::new();
    let mut push_inst_rem = |r: Option<&str>| {
        if let Some(s) = r {
            if inst_seen.insert(s.to_string()) {
                install_rems.push(s.to_string());
            }
        }
    };

    for dup in &install_diag.duplicates {
        push_inst_rem(dup.remediation.as_deref());
        let ver_text = dup
            .version
            .as_deref()
            .map(clean_diag_text)
            .unwrap_or_else(|| {
                if dup.version_timed_out {
                    "version timed out".to_string()
                } else {
                    "version unknown".to_string()
                }
            });
        findings.push(DoctorFinding {
            check: "installs".to_string(),
            severity: if dup.shadows_current { "error" } else { "warn" }.to_string(),
            code: if dup.shadows_current {
                "path-shadowed"
            } else {
                "duplicate-install"
            }
            .to_string(),
            message: format!(
                "{} {} ({ver_text}, {})",
                if dup.shadows_current {
                    "PATH shadowed by"
                } else {
                    "Duplicate pdd install:"
                },
                clean_diag_text(&shorten_home_path(&dup.path, Some(&home))),
                clean_diag_text(&dup.kind)
            ),
            path: Some(dup.path.clone()),
            remediation: dup.remediation.clone(),
        });
    }

    for split in &install_diag.shell_splits {
        push_inst_rem(split.remediation.as_deref());
        let ver_text = split
            .version
            .as_deref()
            .map(|v| format!(" ({})", clean_diag_text(v)))
            .unwrap_or_default();
        let curr_ver = pdd_version
            .as_deref()
            .map(|v| format!(" ({})", clean_diag_text(v)))
            .unwrap_or_default();
        let resolved = split.resolved_path.as_deref().unwrap_or("");
        findings.push(DoctorFinding {
            check: "installs".to_string(),
            severity: "error".to_string(),
            code: "login-shell-split".to_string(),
            message: format!(
                "{} -lc resolves {}{ver_text} instead of {}{curr_ver}",
                clean_diag_text(&split.name),
                clean_diag_text(&shorten_home_path(resolved, Some(&home))),
                clean_diag_text(&shorten_home_path(&install_diag.current.path, Some(&home)))
            ),
            path: split.resolved_path.clone(),
            remediation: split.remediation.clone(),
        });
    }

    if let Some(ref f) = install_diag.unscoped_npm.foreign {
        push_inst_rem(install_diag.unscoped_npm.remediation.as_deref());
        findings.push(DoctorFinding {
            check: "installs".to_string(),
            severity: "error".to_string(),
            code: "unscoped-npm-foreign".to_string(),
            message: format!(
                "Unrelated npm package \"pdd\" at {}",
                clean_diag_text(&shorten_home_path(f, Some(&home)))
            ),
            path: Some(f.clone()),
            remediation: install_diag.unscoped_npm.remediation.clone(),
        });
    }
    if let Some(ref l) = install_diag.unscoped_npm.legacy {
        push_inst_rem(install_diag.unscoped_npm.remediation.as_deref());
        findings.push(DoctorFinding {
            check: "installs".to_string(),
            severity: "error".to_string(),
            code: "unscoped-npm-legacy".to_string(),
            message: format!(
                "Legacy unscoped npm package \"pdd\" at {}",
                clean_diag_text(&shorten_home_path(l, Some(&home)))
            ),
            path: Some(l.clone()),
            remediation: install_diag.unscoped_npm.remediation.clone(),
        });
    }

    let legacy_shell_blocks = find_legacy_shell_blocks(opts.env, &home);
    for shell_path in &legacy_shell_blocks {
        let shown = clean_diag_text(&shorten_home_path(
            &shell_path.to_string_lossy(),
            Some(&home),
        ));
        let rem = "Run `pdd uninstall` (or `pdd accounts auto off`) to remove legacy shell blocks.";
        push_inst_rem(Some(rem));
        findings.push(DoctorFinding {
            check: "installs".to_string(),
            severity: "warn".to_string(),
            code: "legacy-shell-block".to_string(),
            message: format!("Legacy pdd accounts auto block found in {shown}"),
            path: Some(shell_path.to_string_lossy().into_owned()),
            remediation: Some(rem.to_string()),
        });
    }

    let (git_check, git_findings) = check_git_health(
        opts.cwd,
        opts.env,
        spawn_fn,
        timeout,
        opts.spawn_override.is_some(),
    );
    findings.extend(git_findings);

    let (runtime_client_check, runtime_client_findings) = check_runtime_client_health(opts, &home);
    findings.extend(runtime_client_findings);

    let (skills_check, skills_findings) = check_skills_health(
        opts.package_root,
        opts.env,
        &home,
        pdd_version.as_deref().unwrap_or("0.0.0"),
    );
    findings.extend(skills_findings);

    let (mcp_check, mcp_findings) = check_mcp_health(opts.cwd, opts.env, &home, &install_diag);
    findings.extend(mcp_findings);

    let (instructions_check, instructions_findings) =
        check_instructions_health(opts.cwd, &home, opts.env);
    findings.extend(instructions_findings);

    let (gh_check, gh_findings) = check_gh_health(opts.cwd, opts.env, &home, spawn_fn, timeout);
    findings.extend(gh_findings);

    let (cloud_access_check, cloud_access_findings) = check_cloud_access_health_with_hooks(
        opts.env,
        &home,
        gh_check.authenticated,
        timeout,
        opts.hosts_override_path,
        opts.cloud_probe_override,
    );
    findings.extend(cloud_access_findings);

    let next_steps = doctor_next_steps(
        opts.env,
        Path::new(&home),
        git_check.working,
        node_supported,
        &gh_check,
    );

    let installs_check = DoctorInstallsCheck {
        status: if install_diag.has_conflict || !legacy_shell_blocks.is_empty() {
            "warn"
        } else {
            "ok"
        }
        .to_string(),
        current: install_diag.current,
        installs: install_diag.installs,
        duplicates: install_diag.duplicates,
        path_selected: install_diag.path_selected,
        shadowed_on_path: install_diag.shadowed_on_path,
        unscoped_npm: install_diag.unscoped_npm,
        login_shells: install_diag.login_shells,
        shell_splits: install_diag.shell_splits,
        remediations: install_rems,
    };

    let live_local_root = git_root(opts.cwd).unwrap_or_else(|| opts.cwd.to_path_buf());
    let live_local_decl = load_repo_live_local_declarations(&live_local_root);
    let checklist = if live_local_decl.is_declared() {
        let mut probe_env = opts.env.clone();
        if !home.is_empty() {
            probe_env
                .entry("HOME".to_string())
                .or_insert_with(|| home.clone());
        }
        let snapshot =
            probe_host_readiness_readonly(&live_local_root, &live_local_decl, &probe_env, timeout);
        Some(snapshot.build_checklist(&live_local_decl))
    } else {
        None
    };
    let live_local_issues = checklist
        .as_ref()
        .map_or(0, LiveLocalChecklist::actionable_count);

    let actionable_count = findings
        .iter()
        .filter(|f| f.severity == "error" || f.severity == "warn")
        .count()
        + live_local_issues;
    let advisory_count = findings.iter().filter(|f| f.severity == "advisory").count();
    let exit_code = if actionable_count > 0 { 1 } else { 0 };

    let mut all_remediations = Vec::new();
    for f in &findings {
        if f.severity == "error" || f.severity == "warn" {
            if let Some(ref r) = f.remediation {
                if !all_remediations.contains(r) {
                    all_remediations.push(r.clone());
                }
            }
        }
    }
    if all_remediations.iter().any(|r| r == "pdd setup --yes") {
        all_remediations.retain(|r| r != "pdd setup");
    }

    DoctorReport {
        schema_version: "pdd.doctor.v1".to_string(),
        runtime_engine: "rust".to_string(),
        ok: exit_code == 0,
        exit_code,
        summary: DoctorSummary {
            issues: actionable_count,
            advisories: advisory_count,
        },
        checks: DoctorChecks {
            runtime: runtime_check,
            git: git_check,
            runtime_client: runtime_client_check,
            version_pin: version_pin_check,
            installs: installs_check,
            skills: skills_check,
            mcp: mcp_check,
            instructions: instructions_check,
            gh: gh_check,
            cloud_access: cloud_access_check,
        },
        findings,
        remediations: all_remediations,
        next_steps,
        checklist,
    }
}

/// Numbered steps based on local state. The cloud advisory reports when an
/// authenticated caller should check live access status.
fn doctor_next_steps(
    env: &BTreeMap<String, String>,
    home: &Path,
    git_working: bool,
    node_supported: bool,
    gh: &DoctorGhCheck,
) -> Vec<NextStep> {
    let privilege = detect_privilege(env);
    let mut steps = Vec::new();
    if !git_working {
        steps.push(prereq_step("git", privilege, env));
    }
    if !node_supported {
        steps.push(prereq_step("node", privilege, env));
    }
    if !gh.installed {
        steps.push(prereq_step("gh", privilege, env));
    }
    let agents = detect_installed_agents(home, env);
    steps.extend(step_install_agents(&agents, &[]));
    if !gh.authenticated {
        steps.push(step_gh_login());
        steps.push(step_request_access());
    }
    let with_account = providers_with_local_account(env, home);
    steps.extend(account_steps(&agents, |p| {
        with_account.iter().any(|q| q == p)
    }));
    steps
}

pub fn format_doctor_report(report: &DoctorReport, home: Option<&str>) -> String {
    static BARE_RE: OnceLock<Regex> = OnceLock::new();
    let bare_re =
        BARE_RE.get_or_init(|| Regex::new(r"(?i)^pdd(?:\.(?:cmd|exe))?$").expect("valid"));

    let fmt = |p: &str| clean_diag_text(&shorten_home_path(p, home));
    let runtime = &report.checks.runtime;
    let git = &report.checks.git;
    let runtime_client = &report.checks.runtime_client;
    let installs = &report.checks.installs;
    let skills = &report.checks.skills;
    let mcp = &report.checks.mcp;
    let gh = &report.checks.gh;
    let cloud_access = &report.checks.cloud_access;

    let safe_version = clean_diag_text(runtime.pdd_version.as_deref().unwrap_or("unknown"));
    let mut lines = vec![format!("pdd doctor ({safe_version})"), String::new()];

    let runtime_icon = if runtime.status == "ok" { "✓" } else { "⚠" };
    let display_current_bin = installs
        .installs
        .iter()
        .find(|i| i.is_current)
        .map(|i| i.path.as_str())
        .unwrap_or(&runtime.current_bin);
    let is_native = matches!(runtime.install_kind.as_str(), "native-binary" | "pypi");
    let node_detail = match runtime.node_version.as_deref() {
        Some(v) => {
            let clean_v = clean_diag_text(v);
            if is_supported_node_version(v) {
                if is_native {
                    format!("native binary (Node v{clean_v} on PATH)")
                } else {
                    format!("Node v{clean_v}")
                }
            } else if is_native {
                format!("native binary (Node v{clean_v} < {MIN_NODE_VERSION_STR} required)")
            } else {
                format!("Node v{clean_v} (< {MIN_NODE_VERSION_STR} required)")
            }
        }
        None => {
            if is_native {
                format!("native binary (Node >= {MIN_NODE_VERSION_STR} not found)")
            } else {
                format!("Node >= {MIN_NODE_VERSION_STR} not found")
            }
        }
    };
    lines.push(format!(
        "{runtime_icon} CLI & Node      pdd {safe_version} ({} · {}) · {node_detail}",
        clean_diag_text(&runtime.install_kind),
        fmt(display_current_bin)
    ));
    if let Some(ref rem) = runtime.remediation {
        lines.push(format!("    fix: {}", clean_diag_text(rem)));
    }

    match git.status.as_str() {
        "ok" => {
            let ver = git
                .version
                .as_deref()
                .map(|v| format!("git {}", clean_diag_text(v)))
                .unwrap_or_else(|| "git found".to_string());
            lines.push(format!("✓ Git             {ver}"));
        }
        "warn" => {
            lines.push(
                "⚠ Git             git on PATH failed `git --version` (stub or broken install)"
                    .to_string(),
            );
            if let Some(ref rem) = git.remediation {
                lines.push(format!("    fix: {}", clean_diag_text(rem)));
            }
        }
        _ => {
            let hint = git
                .remediation
                .as_deref()
                .map(|r| format!(" — {}", clean_diag_text(r)))
                .unwrap_or_default();
            let adv = clean_diag_text(git.advisory.as_deref().unwrap_or("git not found on PATH"));
            lines.push(format!("– Git             {adv}{hint}"));
        }
    }

    match runtime_client.status.as_str() {
        "ok" => {
            let ver = clean_diag_text(runtime_client.version.as_deref().unwrap_or("unknown"));
            let src = clean_diag_text(runtime_client.source.as_deref().unwrap_or("managed"));
            lines.push(format!(
                "✓ Runtime client  {RUNTIME_CLIENT_PACKAGE_NAME}@{ver} ({src})"
            ));
        }
        "warn" => {
            let detail = runtime_client
                .path
                .as_deref()
                .map(|p| format!("invalid override ({})", fmt(p)))
                .unwrap_or_else(|| "invalid configuration".to_string());
            lines.push(format!("⚠ Runtime client  {detail}"));
            if let Some(ref rem) = runtime_client.remediation {
                lines.push(format!("    fix: {}", clean_diag_text(rem)));
            }
        }
        _ => {
            let adv = clean_diag_text(
                runtime_client
                    .advisory
                    .as_deref()
                    .unwrap_or("@promptdriven/runtime-client cache not staged yet"),
            );
            lines.push(format!("– Runtime client  {adv}"));
        }
    }

    let version_pin = &report.checks.version_pin;
    if version_pin.cli_version.is_some()
        || version_pin.min_cli_version.is_some()
        || version_pin.status != "ok"
    {
        if version_pin.status == "ok" {
            let mut specs = Vec::new();
            if let Some(ref cv) = version_pin.cli_version {
                specs.push(format!("cli_version: \"{}\"", clean_diag_text(cv)));
            }
            if let Some(ref mcv) = version_pin.min_cli_version {
                specs.push(format!("min_cli_version: \"{}\"", clean_diag_text(mcv)));
            }
            lines.push(format!(
                "✓ Version pin     pdd {safe_version} satisfies pdd.json ({})",
                specs.join(", ")
            ));
        } else {
            let msg = clean_diag_text(
                version_pin
                    .message
                    .as_deref()
                    .unwrap_or("CLI version does not satisfy pdd.json"),
            );
            lines.push(format!("⚠ Version pin     {msg}"));
            if let Some(ref rem) = version_pin.remediation {
                lines.push(format!("    fix: {}", clean_diag_text(rem)));
            }
        }
    }

    let install_icon = if installs.status == "ok" {
        "✓"
    } else {
        "⚠"
    };
    if installs.status == "ok" {
        let matched: Vec<String> = installs
            .login_shells
            .iter()
            .filter(|s| s.status == "match")
            .map(|s| format!("{} -lc", clean_diag_text(&s.name)))
            .collect();
        let shell_text = if matched.is_empty() {
            "no conflicts detected".to_string()
        } else {
            format!("{} match", matched.join(" & "))
        };
        lines.push(format!(
            "{install_icon} Installs & PATH single install · {shell_text}"
        ));
    } else {
        let count = installs.installs.len();
        let split_note = if installs.shell_splits.is_empty() {
            String::new()
        } else {
            let names: Vec<String> = installs
                .shell_splits
                .iter()
                .map(|s| format!("{} -lc", clean_diag_text(&s.name)))
                .collect();
            format!("; {} mismatch", names.join(", "))
        };
        lines.push(format!(
            "{install_icon} Installs & PATH {count} pdd install{} detected{split_note}",
            if count == 1 { "" } else { "s" }
        ));
        for dup in &installs.duplicates {
            let ver = dup
                .version
                .as_deref()
                .map(clean_diag_text)
                .unwrap_or_else(|| {
                    if dup.version_timed_out {
                        "version timed out".to_string()
                    } else {
                        "version unknown".to_string()
                    }
                });
            let label = if dup.shadows_current {
                "shadowing PATH".to_string()
            } else {
                clean_diag_text(&dup.kind)
            };
            lines.push(format!("  • {} ({ver}, {label})", fmt(&dup.path)));
            if let Some(ref rem) = dup.remediation {
                lines.push(format!("    fix: {}", clean_diag_text(rem)));
            }
        }
        for split in &installs.shell_splits {
            let ver = split
                .version
                .as_deref()
                .map(|v| format!(" ({})", clean_diag_text(v)))
                .unwrap_or_default();
            let curr_ver = if runtime.pdd_version.is_some() {
                format!(" ({safe_version})")
            } else {
                String::new()
            };
            let resolved = split.resolved_path.as_deref().unwrap_or("");
            lines.push(format!(
                "  • shell split: {} -lc resolves {}{ver} instead of {}{curr_ver}",
                clean_diag_text(&split.name),
                fmt(resolved),
                fmt(display_current_bin)
            ));
            if let Some(ref rem) = split.remediation {
                if !installs
                    .duplicates
                    .iter()
                    .any(|d| d.remediation.as_deref() == Some(rem.as_str()))
                {
                    lines.push(format!("    fix: {}", clean_diag_text(rem)));
                }
            }
        }
        if let Some(ref f) = installs.unscoped_npm.foreign {
            lines.push(format!("  • unrelated npm package \"pdd\" at {}", fmt(f)));
            if let Some(ref rem) = installs.unscoped_npm.remediation {
                lines.push(format!("    fix: {}", clean_diag_text(rem)));
            }
        }
        if let Some(ref l) = installs.unscoped_npm.legacy {
            lines.push(format!("  • unscoped npm package \"pdd\" at {}", fmt(l)));
            if let Some(ref rem) = installs.unscoped_npm.remediation {
                lines.push(format!("    fix: {}", clean_diag_text(rem)));
            }
        }
        for legacy in report
            .findings
            .iter()
            .filter(|f| f.check == "installs" && f.code == "legacy-shell-block")
        {
            lines.push(format!("  • {}", clean_diag_text(&legacy.message)));
            if let Some(ref rem) = legacy.remediation {
                lines.push(format!("    fix: {}", clean_diag_text(rem)));
            }
        }
    }

    let skills_icon = if skills.status == "ok" { "✓" } else { "⚠" };
    if skills.status == "ok" {
        let ok_parts: Vec<String> = skills
            .roots
            .iter()
            .filter(|r| r.status == "current" || r.status == "plugin-managed")
            .map(|r| {
                if r.status == "plugin-managed" {
                    format!("{} (plugin)", clean_diag_text(&r.agent))
                } else {
                    fmt(&r.root)
                }
            })
            .collect();
        let summary = if ok_parts.is_empty() {
            "none configured".to_string()
        } else {
            ok_parts.join(", ")
        };
        lines.push(format!(
            "{skills_icon} Agent skills    {summary} ({safe_version})"
        ));
    } else {
        let skill_findings: Vec<&DoctorFinding> = report
            .findings
            .iter()
            .filter(|f| f.check == "skills")
            .collect();
        lines.push(format!(
            "{skills_icon} Agent skills    {} issue{} found",
            skill_findings.len(),
            if skill_findings.len() == 1 { "" } else { "s" }
        ));
        let mcp_has_setup_yes = mcp.status != "ok"
            && !mcp.agents.is_empty()
            && report
                .findings
                .iter()
                .any(|f| f.check == "mcp" && f.remediation.as_deref() == Some("pdd setup --yes"));
        let mut fix_counts: std::collections::HashMap<String, usize> =
            std::collections::HashMap::new();
        let items: Vec<(String, Option<String>)> = skill_findings
            .iter()
            .map(|f| {
                let fix = f.remediation.as_deref().map(clean_diag_text).filter(|fx| {
                    !(mcp_has_setup_yes && (fx == "pdd setup --yes" || fx == "pdd setup"))
                });
                if let Some(ref fx) = fix {
                    *fix_counts.entry(fx.clone()).or_insert(0) += 1;
                }
                (clean_diag_text(&f.message), fix)
            })
            .collect();
        let mut shared_fixes = Vec::new();
        let mut seen_shared = std::collections::HashSet::new();
        for (bullet, fix) in items {
            lines.push(format!("  • {bullet}"));
            if let Some(fx) = fix {
                if fix_counts.get(&fx).copied().unwrap_or(0) == 1 {
                    lines.push(format!("    fix: {fx}"));
                } else if seen_shared.insert(fx.clone()) {
                    shared_fixes.push(fx);
                }
            }
        }
        for fx in shared_fixes {
            lines.push(format!("    fix: {fx}"));
        }
    }

    let mcp_icon = if mcp.status == "ok" {
        "✓"
    } else if mcp.status == "advisory" {
        "–"
    } else {
        "⚠"
    };
    if mcp.agents.is_empty() {
        lines.push("✓ Agent MCP       no supported coding agents detected".to_string());
    } else if mcp.status == "ok" {
        let all_pinned = mcp.agents.iter().all(|a| {
            a.configured_bin
                .as_deref()
                .is_some_and(|b| !bare_re.is_match(b))
        });
        let names = mcp
            .agents
            .iter()
            .map(|a| clean_diag_text(&a.name))
            .collect::<Vec<_>>()
            .join(", ");
        let label = if all_pinned {
            "pinned to current pdd"
        } else {
            "configured"
        };
        lines.push(format!("{mcp_icon} Agent MCP       {names} ({label})"));
    } else {
        let mcp_findings: Vec<&DoctorFinding> = report
            .findings
            .iter()
            .filter(|f| f.check == "mcp")
            .collect();
        let issue_count = mcp_findings
            .iter()
            .filter(|f| f.severity != "advisory")
            .count();
        let summary_label = if mcp.status == "advisory" {
            format!(
                "{} {}",
                mcp_findings.len(),
                if mcp_findings.len() == 1 {
                    "advisory"
                } else {
                    "advisories"
                }
            )
        } else {
            format!(
                "{issue_count} issue{} found",
                if issue_count == 1 { "" } else { "s" }
            )
        };
        lines.push(format!("{mcp_icon} Agent MCP       {summary_label}"));
        let mut fix_counts: std::collections::HashMap<String, usize> =
            std::collections::HashMap::new();
        let items: Vec<(String, Option<String>)> = mcp_findings
            .iter()
            .map(|f| {
                let fix = f.remediation.as_deref().map(clean_diag_text);
                if let Some(ref fx) = fix {
                    *fix_counts.entry(fx.clone()).or_insert(0) += 1;
                }
                (clean_diag_text(&f.message), fix)
            })
            .collect();
        let mut shared_fixes = Vec::new();
        let mut seen_shared = std::collections::HashSet::new();
        for (bullet, fix) in items {
            lines.push(format!("  • {bullet}"));
            if let Some(fx) = fix {
                if fix_counts.get(&fx).copied().unwrap_or(0) == 1 {
                    lines.push(format!("    fix: {fx}"));
                } else if seen_shared.insert(fx.clone()) {
                    shared_fixes.push(fx);
                }
            }
        }
        for fx in shared_fixes {
            lines.push(format!("    fix: {fx}"));
        }
    }

    format_instructions_section(report, &mut lines);

    let gh_icon = if gh.status == "ok" { "✓" } else { "–" };
    if gh.status == "ok" {
        lines.push(format!(
            "{gh_icon} GitHub CLI      gh signed in (ready for live previews)"
        ));
    } else {
        let hint = gh
            .remediation
            .as_deref()
            .map(|r| format!(" — {}", clean_diag_text(r)))
            .unwrap_or_default();
        let adv = clean_diag_text(gh.advisory.as_deref().unwrap_or(""));
        lines.push(format!("{gh_icon} GitHub CLI      {adv}{hint}"));
    }

    match cloud_access.status.as_str() {
        "ok" => {
            let n = cloud_access.enrolled_accounts;
            lines.push(format!(
                "✓ PDD Cloud       gh authenticated · {n} account{} cached",
                if n == 1 { "" } else { "s" }
            ));
        }
        "warn" => {
            let cloud_findings: Vec<&DoctorFinding> = report
                .findings
                .iter()
                .filter(|f| f.check == "cloud_access")
                .collect();
            let issue_count = cloud_findings
                .iter()
                .filter(|f| f.severity != "advisory")
                .count();
            let advisory_count = cloud_findings
                .iter()
                .filter(|f| f.severity == "advisory")
                .count();
            if cloud_findings.is_empty() {
                let fallback = clean_diag_text(
                    cloud_access
                        .advisory
                        .as_deref()
                        .unwrap_or("Cloud Accounts check reported an actionable issue"),
                );
                lines.push(format!("⚠ PDD Cloud       {fallback}"));
                if let Some(ref rem) = cloud_access.remediation {
                    lines.push(format!("    fix: {}", clean_diag_text(rem)));
                }
            } else {
                if advisory_count == 0 {
                    lines.push(format!(
                        "⚠ PDD Cloud       {issue_count} issue{} found",
                        if issue_count == 1 { "" } else { "s" }
                    ));
                } else {
                    lines.push(format!(
                        "⚠ PDD Cloud       {issue_count} issue{}, {advisory_count} {}",
                        if issue_count == 1 { "" } else { "s" },
                        if advisory_count == 1 {
                            "advisory"
                        } else {
                            "advisories"
                        }
                    ));
                }
                let mut fix_counts: std::collections::HashMap<String, usize> =
                    std::collections::HashMap::new();
                // List actionable warnings before advisories, labeling advisories clearly when mixed.
                let ordered: Vec<&DoctorFinding> = cloud_findings
                    .iter()
                    .copied()
                    .filter(|f| f.severity != "advisory")
                    .chain(
                        cloud_findings
                            .iter()
                            .copied()
                            .filter(|f| f.severity == "advisory"),
                    )
                    .collect();
                let items: Vec<(String, Option<String>)> = ordered
                    .iter()
                    .map(|f| {
                        let fix = f
                            .remediation
                            .as_deref()
                            .map(clean_diag_text)
                            .filter(|s| !s.is_empty());
                        if let Some(ref fx) = fix {
                            *fix_counts.entry(fx.clone()).or_insert(0) += 1;
                        }
                        let text = clean_diag_text(&f.message);
                        let bullet = if f.severity == "advisory" && issue_count > 0 {
                            format!("(advisory) {text}")
                        } else {
                            text
                        };
                        (bullet, fix)
                    })
                    .collect();
                let mut shared_fixes = Vec::new();
                let mut seen_shared = std::collections::HashSet::new();
                for (bullet, fix) in items {
                    lines.push(format!("  • {bullet}"));
                    if let Some(fx) = fix {
                        if fix_counts.get(&fx).copied().unwrap_or(0) == 1 {
                            lines.push(format!("    fix: {fx}"));
                        } else if seen_shared.insert(fx.clone()) {
                            shared_fixes.push(fx);
                        }
                    }
                }
                for fx in shared_fixes {
                    lines.push(format!("    fix: {fx}"));
                }
            }
        }
        _ => {
            let cloud_advisories: Vec<&DoctorFinding> = report
                .findings
                .iter()
                .filter(|f| f.check == "cloud_access" && f.severity == "advisory")
                .collect();
            if !matches!(cloud_access.reachability.status.as_str(), "ok" | "skipped") {
                let mut printed_fixes = std::collections::HashSet::new();
                if let Some(ref msg) = cloud_access.reachability.message {
                    lines.push(format!("– PDD Cloud       {}", clean_diag_text(msg)));
                    if let Some(ref next_step) = cloud_access.reachability.next_step {
                        let clean_next = clean_diag_text(next_step);
                        if !clean_next.is_empty() && printed_fixes.insert(clean_next.clone()) {
                            lines.push(format!("    fix: {clean_next}"));
                        }
                    }
                } else {
                    let adv =
                        clean_diag_text(cloud_access.advisory.as_deref().unwrap_or(
                            "run `pdd request-access --status` to check PDD Cloud access",
                        ));
                    lines.push(format!("– PDD Cloud       {adv}"));
                }
                for extra in cloud_advisories
                    .iter()
                    .filter(|f| f.code != "cloud-accounts-unreachable")
                {
                    let msg = clean_diag_text(&extra.message);
                    if !msg.is_empty() {
                        lines.push(format!("  • {msg}"));
                    }
                    if let Some(ref rem) = extra.remediation {
                        let clean_rem = clean_diag_text(rem);
                        if !clean_rem.is_empty() && printed_fixes.insert(clean_rem.clone()) {
                            lines.push(format!("    fix: {clean_rem}"));
                        }
                    }
                }
            } else {
                let adv = clean_diag_text(
                    cloud_access
                        .advisory
                        .as_deref()
                        .unwrap_or("run `pdd request-access --status` to check PDD Cloud access"),
                );
                lines.push(format!("– PDD Cloud       {adv}"));
            }
        }
    }

    if let Some(ref checklist) = report.checklist {
        lines.push(String::new());
        lines.extend(checklist.format_lines());
    }

    lines.push(String::new());
    if !report.ok {
        lines.push(format!(
            "Found {} actionable issue{}.",
            report.summary.issues,
            if report.summary.issues == 1 { "" } else { "s" }
        ));
    }
    if report.next_steps.is_empty() {
        if report.ok {
            lines.push("Healthy: no actionable issues found.".to_string());
        }
    } else {
        lines.push("Next:".to_string());
        lines.extend(AGENT_GUIDE.iter().map(|line| format!("  {line}")));
        lines.extend(format_next_steps(&report.next_steps));
        lines.push(steps_left_line(report.next_steps.len()));
    }
    format!("{}\n", lines.join("\n"))
}

pub struct DoctorRunOutcome {
    pub exit_code: i32,
    pub report: DoctorReport,
    pub output: String,
}

pub fn run_doctor<WOut: Write>(opts: &DoctorOptions<'_>, stdout: &mut WOut) -> DoctorRunOutcome {
    let home = resolve_safe_home(opts.home, opts.env);
    let report = collect_doctor_report(opts);
    let output = if opts.json {
        format!(
            "{}\n",
            serde_json::to_string_pretty(&report).unwrap_or_else(|_| "{}".to_string())
        )
    } else {
        format_doctor_report(&report, (!home.is_empty()).then_some(home.as_str()))
    };
    let _ = stdout.write_all(output.as_bytes());
    DoctorRunOutcome {
        exit_code: report.exit_code,
        report,
        output,
    }
}
