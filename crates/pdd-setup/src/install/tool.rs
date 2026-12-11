// Prompt: prompts/cli/cli-update.prompt.md

//! Optional companion tool installer (`pdd install <tool> [--dry-run] [--json]`).

use crate::install::path_diag::ProbeSpawnFn;
use crate::skills::{find_executable_in_dir, find_executable_on_path};
use pdd_infra::subprocess::{run_direct_command, ExecResult};
use serde::Serialize;
use std::collections::BTreeMap;
use std::io::Write;
use std::path::{Path, PathBuf};

pub const SUPPORTED_TOOLS: &[&str] = &["herdr"];
pub const HERDR_UNIX_INSTALL_COMMAND: &str = "curl -fsSL https://herdr.dev/install.sh | sh";
pub const HERDR_WINDOWS_INSTALL_COMMAND: &str =
    r#"powershell -ExecutionPolicy Bypass -c "irm https://herdr.dev/install.ps1 | iex""#;

const VERSION_PROBE_TIMEOUT_MS: u64 = 3_000;
const INSTALL_TIMEOUT_MS: u64 = 180_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InstallPlatform {
    Linux,
    Macos,
    Windows,
}

impl InstallPlatform {
    pub fn current() -> Self {
        if cfg!(target_os = "macos") {
            Self::Macos
        } else if cfg!(target_os = "windows") {
            Self::Windows
        } else {
            Self::Linux
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Linux => "linux",
            Self::Macos => "macos",
            Self::Windows => "windows",
        }
    }

    pub fn is_windows(self) -> bool {
        matches!(self, Self::Windows)
    }

    pub fn herdr_install_command(self) -> &'static str {
        match self {
            Self::Linux | Self::Macos => HERDR_UNIX_INSTALL_COMMAND,
            Self::Windows => HERDR_WINDOWS_INSTALL_COMMAND,
        }
    }

    pub fn herdr_exec_invocation(self) -> (&'static str, Vec<String>) {
        match self {
            Self::Linux | Self::Macos => (
                "sh",
                vec!["-c".to_string(), HERDR_UNIX_INSTALL_COMMAND.to_string()],
            ),
            Self::Windows => (
                "powershell",
                vec![
                    "-ExecutionPolicy".to_string(),
                    "Bypass".to_string(),
                    "-c".to_string(),
                    "irm https://herdr.dev/install.ps1 | iex".to_string(),
                ],
            ),
        }
    }
}

pub struct InstallToolOptions<'a> {
    pub tool: Option<&'a str>,
    pub dry_run: bool,
    pub json: bool,
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub home: Option<&'a Path>,
    pub platform_override: Option<InstallPlatform>,
    pub spawn_override: Option<ProbeSpawnFn<'a>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstallToolOutcome {
    pub exit_code: i32,
    pub ok: bool,
    pub tool: Option<String>,
    pub installed: bool,
    pub version: Option<String>,
    pub path: Option<String>,
    pub platform: &'static str,
    pub command: Option<String>,
    pub executed: bool,
    pub error: Option<String>,
}

#[derive(Serialize)]
struct InstallToolJsonSuccess<'a> {
    ok: bool,
    tool: &'a str,
    installed: bool,
    version: Option<&'a str>,
    path: Option<&'a str>,
    platform: &'static str,
    command: &'a str,
    executed: bool,
}

#[derive(Serialize)]
struct InstallToolJsonFailure<'a> {
    ok: bool,
    tool: &'a str,
    installed: bool,
    version: Option<&'a str>,
    path: Option<&'a str>,
    platform: &'static str,
    command: &'a str,
    executed: bool,
    error: &'a str,
}

#[derive(Serialize)]
struct InstallToolJsonUsageError<'a> {
    ok: bool,
    tool: Option<&'a str>,
    supported_tools: &'static [&'static str],
    platform: &'static str,
    error: &'a str,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct FoundBinary {
    path: PathBuf,
    on_path: bool,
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

fn sanitize_single_line(raw: &str, max_chars: usize) -> String {
    let cleaned: String = raw
        .chars()
        .map(|c| {
            let code = c as u32;
            if code <= 0x1f || (0x7f..=0x9f).contains(&code) {
                ' '
            } else {
                c
            }
        })
        .take(max_chars)
        .collect();
    cleaned.trim().to_string()
}

fn resolve_home_dir(
    env: &BTreeMap<String, String>,
    explicit_home: Option<&Path>,
) -> Option<PathBuf> {
    if let Some(h) = explicit_home {
        if !h.as_os_str().is_empty() {
            return Some(h.to_path_buf());
        }
    }
    if let Some(h) = env.get("HOME").map(String::as_str).map(str::trim) {
        if !h.is_empty() && Path::new(h).is_absolute() {
            return Some(PathBuf::from(h));
        }
    }
    dirs::home_dir()
}

fn find_herdr_binary(
    env: &BTreeMap<String, String>,
    home: Option<&Path>,
    is_windows: bool,
) -> Option<FoundBinary> {
    if let Some(path) = find_executable_on_path("herdr", env) {
        return Some(FoundBinary {
            path,
            on_path: true,
        });
    }
    if !is_windows {
        if let Some(home_dir) = resolve_home_dir(env, home) {
            let local_bin = home_dir.join(".local").join("bin");
            if let Some(path) = find_executable_in_dir(&local_bin, "herdr", None, false) {
                return Some(FoundBinary {
                    path,
                    on_path: false,
                });
            }
        }
    }
    None
}

fn probe_herdr_version(
    binary_path: &Path,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    spawn: ProbeSpawnFn<'_>,
) -> Option<String> {
    let bin = binary_path.to_string_lossy().into_owned();
    let args = vec!["--version".to_string()];
    let res = spawn(&bin, &args, cwd, env, VERSION_PROBE_TIMEOUT_MS);
    if res.spawn_error().is_some() || res.timed_out() || res.exit_code() != Some(0) {
        return None;
    }
    let candidate = res
        .stdout()
        .lines()
        .chain(res.stderr().lines())
        .map(str::trim)
        .find(|line| !line.is_empty())?;
    let cleaned = sanitize_single_line(candidate, 120);
    (!cleaned.is_empty()).then_some(cleaned)
}

fn first_non_empty_line(text: &str) -> Option<String> {
    let line = text.lines().map(str::trim).find(|l| !l.is_empty())?;
    let cleaned = sanitize_single_line(line, 240);
    (!cleaned.is_empty()).then_some(cleaned)
}

fn format_exec_failure(res: &ExecResult, program: &str, platform: InstallPlatform) -> String {
    if res.timed_out() {
        return format!(
            "installer timed out after {}s while running `{program}`.",
            INSTALL_TIMEOUT_MS / 1000
        );
    }
    if let Some(err) = res.spawn_error() {
        return format!(
            "could not start `{program}` ({}).",
            sanitize_single_line(err, 200)
        );
    }
    let detail = first_non_empty_line(res.stderr()).or_else(|| first_non_empty_line(res.stdout()));
    let exit_desc = match (res.exit_code(), res.signal()) {
        (Some(code), _) => format!("exited with status {code}"),
        (None, Some(sig)) => format!("terminated by signal {sig}"),
        (None, None) => "failed".to_string(),
    };
    let lower_detail = detail
        .as_deref()
        .map(str::to_ascii_lowercase)
        .unwrap_or_default();
    if !platform.is_windows()
        && (res.exit_code() == Some(127)
            || lower_detail.contains("curl: not found")
            || lower_detail.contains("curl: command not found"))
    {
        return match detail {
            Some(d) => format!(
                "installer {exit_desc} ({d}). Ensure `curl` and `sh` are installed and available on PATH."
            ),
            None => format!(
                "installer {exit_desc}. Ensure `curl` and `sh` are installed and available on PATH."
            ),
        };
    }
    match detail {
        Some(d) => format!("installer {exit_desc}: {d}"),
        None => format!("installer {exit_desc}."),
    }
}

fn write_json_line<T: Serialize>(stdout: &mut impl Write, payload: &T) {
    if let Ok(text) = serde_json::to_string_pretty(payload) {
        let _ = writeln!(stdout, "{text}");
    }
}

fn usage_error(
    raw_tool: Option<&str>,
    platform: InstallPlatform,
    json: bool,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
) -> InstallToolOutcome {
    let supported = SUPPORTED_TOOLS.join(", ");
    let sanitized_tool = raw_tool
        .map(|s| sanitize_single_line(s, 64))
        .filter(|s| !s.is_empty());
    let message = match sanitized_tool.as_deref() {
        Some(name) => format!("unknown tool \"{name}\". Supported tools: {supported}."),
        None => format!("missing tool name. Supported tools: {supported}."),
    };
    if json {
        let payload = InstallToolJsonUsageError {
            ok: false,
            tool: sanitized_tool.as_deref(),
            supported_tools: SUPPORTED_TOOLS,
            platform: platform.as_str(),
            error: &message,
        };
        write_json_line(stdout, &payload);
    } else {
        let _ = writeln!(stderr, "pdd install: {message}");
        let _ = writeln!(stderr, "Usage: pdd install <tool> [--dry-run] [--json]");
    }
    InstallToolOutcome {
        exit_code: 2,
        ok: false,
        tool: sanitized_tool,
        installed: false,
        version: None,
        path: None,
        platform: platform.as_str(),
        command: None,
        executed: false,
        error: Some(message),
    }
}

/// Run `pdd install <tool> [--dry-run] [--json]`.
pub fn run_install_tool(
    opts: &InstallToolOptions<'_>,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
) -> InstallToolOutcome {
    let platform = opts
        .platform_override
        .unwrap_or_else(InstallPlatform::current);
    let normalized = opts
        .tool
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_ascii_lowercase);
    let Some(tool_name) = normalized.as_deref() else {
        return usage_error(None, platform, opts.json, stdout, stderr);
    };
    if tool_name != "herdr" {
        return usage_error(opts.tool, platform, opts.json, stdout, stderr);
    }

    let command = platform.herdr_install_command();
    let spawn = opts.spawn_override.unwrap_or(&default_spawn);
    let existing = find_herdr_binary(opts.env, opts.home, platform.is_windows());

    if let Some(found) = existing {
        let path_str = found.path.to_string_lossy().into_owned();
        let version = probe_herdr_version(&found.path, opts.cwd, opts.env, spawn);
        if opts.json {
            let payload = InstallToolJsonSuccess {
                ok: true,
                tool: "herdr",
                installed: true,
                version: version.as_deref(),
                path: Some(&path_str),
                platform: platform.as_str(),
                command,
                executed: false,
            };
            write_json_line(stdout, &payload);
        } else {
            let ver_suffix = version
                .as_deref()
                .map(|v| format!(" ({v})"))
                .unwrap_or_default();
            if opts.dry_run {
                let _ = writeln!(
                    stdout,
                    "Dry run: herdr is already installed at {path_str}{ver_suffix}."
                );
                let _ = writeln!(stdout, "Command: {command}");
                let _ = writeln!(stdout, "To upgrade, run: herdr update");
            } else {
                let _ = writeln!(
                    stdout,
                    "herdr is already installed at {path_str}{ver_suffix}."
                );
                let _ = writeln!(stdout, "To upgrade, run: herdr update");
            }
        }
        return InstallToolOutcome {
            exit_code: 0,
            ok: true,
            tool: Some("herdr".to_string()),
            installed: true,
            version,
            path: Some(path_str),
            platform: platform.as_str(),
            command: Some(command.to_string()),
            executed: false,
            error: None,
        };
    }

    if opts.dry_run {
        if opts.json {
            let payload = InstallToolJsonSuccess {
                ok: true,
                tool: "herdr",
                installed: false,
                version: None,
                path: None,
                platform: platform.as_str(),
                command,
                executed: false,
            };
            write_json_line(stdout, &payload);
        } else {
            let _ = writeln!(
                stdout,
                "Dry run: would install herdr (platform: {}).",
                platform.as_str()
            );
            let _ = writeln!(stdout, "Status: not installed");
            let _ = writeln!(stdout, "Command: {command}");
        }
        return InstallToolOutcome {
            exit_code: 0,
            ok: true,
            tool: Some("herdr".to_string()),
            installed: false,
            version: None,
            path: None,
            platform: platform.as_str(),
            command: Some(command.to_string()),
            executed: false,
            error: None,
        };
    }

    if !opts.json {
        let _ = writeln!(stdout, "Installing herdr using: {command}");
    }
    let (program, args) = platform.herdr_exec_invocation();
    let res = spawn(program, &args, opts.cwd, opts.env, INSTALL_TIMEOUT_MS);
    if res.spawn_error().is_some()
        || res.timed_out()
        || res.signal().is_some()
        || res.exit_code() != Some(0)
    {
        let err_msg = format_exec_failure(&res, program, platform);
        if opts.json {
            let payload = InstallToolJsonFailure {
                ok: false,
                tool: "herdr",
                installed: false,
                version: None,
                path: None,
                platform: platform.as_str(),
                command,
                executed: true,
                error: &err_msg,
            };
            write_json_line(stdout, &payload);
        } else {
            let _ = writeln!(stderr, "pdd install herdr: {err_msg}");
            let _ = writeln!(stderr, "Retry manually with: {command}");
        }
        return InstallToolOutcome {
            exit_code: 1,
            ok: false,
            tool: Some("herdr".to_string()),
            installed: false,
            version: None,
            path: None,
            platform: platform.as_str(),
            command: Some(command.to_string()),
            executed: true,
            error: Some(err_msg),
        };
    }

    let Some(installed) = find_herdr_binary(opts.env, opts.home, platform.is_windows()) else {
        let err_msg = if platform.is_windows() {
            "installer completed, but `herdr` was not found on PATH. Open a new shell or add its install folder to PATH.".to_string()
        } else {
            "installer completed, but `herdr` was not found on PATH or ~/.local/bin/herdr. Open a new shell or add its install folder to PATH.".to_string()
        };
        if opts.json {
            let payload = InstallToolJsonFailure {
                ok: false,
                tool: "herdr",
                installed: false,
                version: None,
                path: None,
                platform: platform.as_str(),
                command,
                executed: true,
                error: &err_msg,
            };
            write_json_line(stdout, &payload);
        } else {
            let _ = writeln!(stderr, "pdd install herdr: {err_msg}");
            let _ = writeln!(stderr, "Retry manually with: {command}");
        }
        return InstallToolOutcome {
            exit_code: 1,
            ok: false,
            tool: Some("herdr".to_string()),
            installed: false,
            version: None,
            path: None,
            platform: platform.as_str(),
            command: Some(command.to_string()),
            executed: true,
            error: Some(err_msg),
        };
    };

    let path_str = installed.path.to_string_lossy().into_owned();
    let version = probe_herdr_version(&installed.path, opts.cwd, opts.env, spawn);
    if opts.json {
        let payload = InstallToolJsonSuccess {
            ok: true,
            tool: "herdr",
            installed: true,
            version: version.as_deref(),
            path: Some(&path_str),
            platform: platform.as_str(),
            command,
            executed: true,
        };
        write_json_line(stdout, &payload);
    } else {
        let ver_suffix = version
            .as_deref()
            .map(|v| format!(" ({v})"))
            .unwrap_or_default();
        let _ = writeln!(stdout, "Installed herdr at {path_str}{ver_suffix}.");
        if !installed.on_path && !platform.is_windows() {
            let _ = writeln!(
                stdout,
                "Note: add ~/.local/bin to your PATH to run `herdr` directly."
            );
        }
    }
    InstallToolOutcome {
        exit_code: 0,
        ok: true,
        tool: Some("herdr".to_string()),
        installed: true,
        version,
        path: Some(path_str),
        platform: platform.as_str(),
        command: Some(command.to_string()),
        executed: true,
        error: None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::Value;
    use std::fs;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use tempfile::tempdir;

    #[cfg(unix)]
    fn write_mock_herdr(dir: &Path, version_output: &str) -> PathBuf {
        use std::os::unix::fs::PermissionsExt;
        fs::create_dir_all(dir).unwrap();
        let bin = dir.join("herdr");
        fs::write(&bin, format!("#!/bin/sh\necho '{version_output}'\n")).unwrap();
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).unwrap();
        bin
    }

    fn base_env(home: &Path, path_dir: &Path) -> BTreeMap<String, String> {
        let mut env = BTreeMap::new();
        env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
        env.insert("PATH".to_string(), path_dir.to_string_lossy().into_owned());
        env
    }

    #[test]
    fn missing_and_unknown_tool_return_exit_2_plain_and_json() {
        let tmp = tempdir().unwrap();
        let env = base_env(tmp.path(), &tmp.path().join("empty-bin"));

        for (tool, expected_err) in [
            (None, "missing tool name"),
            (Some("   "), "missing tool name"),
            (Some("bogus"), "unknown tool \"bogus\""),
        ] {
            let mut out = Vec::new();
            let mut err = Vec::new();
            let res = run_install_tool(
                &InstallToolOptions {
                    tool,
                    dry_run: false,
                    json: false,
                    cwd: tmp.path(),
                    env: &env,
                    home: Some(tmp.path()),
                    platform_override: Some(InstallPlatform::Linux),
                    spawn_override: None,
                },
                &mut out,
                &mut err,
            );
            assert_eq!(res.exit_code, 2);
            assert!(!res.ok);
            assert!(out.is_empty());
            let stderr_s = String::from_utf8(err).unwrap();
            assert!(stderr_s.contains(expected_err), "stderr={stderr_s}");
            assert!(stderr_s.contains("herdr"), "stderr={stderr_s}");

            let mut j_out = Vec::new();
            let mut j_err = Vec::new();
            let j_res = run_install_tool(
                &InstallToolOptions {
                    tool,
                    dry_run: false,
                    json: true,
                    cwd: tmp.path(),
                    env: &env,
                    home: Some(tmp.path()),
                    platform_override: Some(InstallPlatform::Macos),
                    spawn_override: None,
                },
                &mut j_out,
                &mut j_err,
            );
            assert_eq!(j_res.exit_code, 2);
            assert!(j_err.is_empty());
            let parsed: Value = serde_json::from_slice(&j_out).unwrap();
            assert_eq!(parsed["ok"], false);
            assert_eq!(parsed["platform"], "macos");
            assert_eq!(parsed["supported_tools"], serde_json::json!(["herdr"]));
            assert!(parsed["error"].as_str().unwrap().contains(expected_err));
        }
    }

    #[test]
    fn dry_run_never_executes_and_reports_exact_platform_commands() {
        let tmp = tempdir().unwrap();
        let env = base_env(tmp.path(), &tmp.path().join("empty-bin"));
        let calls = AtomicUsize::new(0);
        let spawn = |_p: &str,
                     _a: &[String],
                     _c: &Path,
                     _e: &BTreeMap<String, String>,
                     _t: u64|
         -> ExecResult {
            calls.fetch_add(1, Ordering::SeqCst);
            panic!("dry-run must never spawn subprocesses");
        };

        for (platform, expected_plat, expected_cmd) in [
            (InstallPlatform::Linux, "linux", HERDR_UNIX_INSTALL_COMMAND),
            (InstallPlatform::Macos, "macos", HERDR_UNIX_INSTALL_COMMAND),
            (
                InstallPlatform::Windows,
                "windows",
                HERDR_WINDOWS_INSTALL_COMMAND,
            ),
        ] {
            let mut out = Vec::new();
            let mut err = Vec::new();
            let res = run_install_tool(
                &InstallToolOptions {
                    tool: Some("HERDR"),
                    dry_run: true,
                    json: true,
                    cwd: tmp.path(),
                    env: &env,
                    home: Some(tmp.path()),
                    platform_override: Some(platform),
                    spawn_override: Some(&spawn),
                },
                &mut out,
                &mut err,
            );
            assert_eq!(res.exit_code, 0);
            assert!(err.is_empty());
            let parsed: Value = serde_json::from_slice(&out).unwrap();
            assert_eq!(parsed["ok"], true);
            assert_eq!(parsed["tool"], "herdr");
            assert_eq!(parsed["installed"], false);
            assert_eq!(parsed["version"], Value::Null);
            assert_eq!(parsed["path"], Value::Null);
            assert_eq!(parsed["platform"], expected_plat);
            assert_eq!(parsed["command"], expected_cmd);
            assert_eq!(parsed["executed"], false);
        }
        assert_eq!(calls.load(Ordering::SeqCst), 0);
    }

    #[cfg(unix)]
    #[test]
    fn already_installed_on_path_and_local_bin_skips_installer() {
        let tmp = tempdir().unwrap();
        let path_dir = tmp.path().join("bin");
        let bin = write_mock_herdr(&path_dir, "herdr 0.9.5");
        let env = base_env(tmp.path(), &path_dir);

        let mut out = Vec::new();
        let mut err = Vec::new();
        let res = run_install_tool(
            &InstallToolOptions {
                tool: Some("Herdr"),
                dry_run: false,
                json: false,
                cwd: tmp.path(),
                env: &env,
                home: Some(tmp.path()),
                platform_override: Some(InstallPlatform::Linux),
                spawn_override: None,
            },
            &mut out,
            &mut err,
        );
        assert_eq!(res.exit_code, 0);
        assert!(res.installed);
        assert!(!res.executed);
        assert_eq!(res.version.as_deref(), Some("herdr 0.9.5"));
        assert_eq!(res.path.as_deref(), Some(bin.to_string_lossy().as_ref()));
        let stdout_s = String::from_utf8(out).unwrap();
        assert!(stdout_s.contains("already installed"), "stdout={stdout_s}");
        assert!(stdout_s.contains("herdr update"), "stdout={stdout_s}");

        // Also detect ~/.local/bin/herdr when PATH is empty, including with --dry-run --json.
        let home2 = tempdir().unwrap();
        let local_bin = home2.path().join(".local/bin");
        let bin2 = write_mock_herdr(&local_bin, "herdr 0.9.5");
        let env2 = base_env(home2.path(), &home2.path().join("empty-bin"));
        let mut j_out = Vec::new();
        let mut j_err = Vec::new();
        let j_res = run_install_tool(
            &InstallToolOptions {
                tool: Some("herdr"),
                dry_run: true,
                json: true,
                cwd: home2.path(),
                env: &env2,
                home: Some(home2.path()),
                platform_override: Some(InstallPlatform::Linux),
                spawn_override: None,
            },
            &mut j_out,
            &mut j_err,
        );
        assert_eq!(j_res.exit_code, 0);
        assert!(j_err.is_empty());
        let parsed: Value = serde_json::from_slice(&j_out).unwrap();
        assert_eq!(parsed["ok"], true);
        assert_eq!(parsed["installed"], true);
        assert_eq!(parsed["executed"], false);
        assert_eq!(parsed["version"], "herdr 0.9.5");
        assert_eq!(parsed["path"], bin2.to_string_lossy().as_ref());
        assert_eq!(parsed["command"], HERDR_UNIX_INSTALL_COMMAND);
    }

    #[cfg(unix)]
    fn fake_exec(exit_code: i32, stdout: &str, stderr: &str, cwd: &Path) -> ExecResult {
        let script = format!("printf '%s' \"$OUT\"; printf '%s' \"$ERR\" >&2; exit {exit_code}");
        let mut env = BTreeMap::new();
        env.insert("OUT".to_string(), stdout.to_string());
        env.insert("ERR".to_string(), stderr.to_string());
        run_direct_command("/bin/sh", &["-c".to_string(), script], cwd, &env, 3_000)
    }

    #[cfg(unix)]
    #[test]
    fn real_execution_installs_verifies_and_handles_failures() {
        let tmp = tempdir().unwrap();
        let empty_path = tmp.path().join("empty-bin");
        let env = base_env(tmp.path(), &empty_path);
        let local_bin = tmp.path().join(".local/bin");

        // 1. Mock installer creates ~/.local/bin/herdr -> verified & returns exit 0.
        let spawn_ok = |program: &str,
                        args: &[String],
                        cwd: &Path,
                        _env: &BTreeMap<String, String>,
                        _timeout: u64|
         -> ExecResult {
            if program == "sh" {
                assert_eq!(args, &["-c", HERDR_UNIX_INSTALL_COMMAND]);
                let _ = write_mock_herdr(&local_bin, "herdr 0.9.5");
                fake_exec(0, "installed\n", "", cwd)
            } else {
                fake_exec(0, "herdr 0.9.5\n", "", cwd)
            }
        };
        let mut out = Vec::new();
        let mut err = Vec::new();
        let res = run_install_tool(
            &InstallToolOptions {
                tool: Some("herdr"),
                dry_run: false,
                json: true,
                cwd: tmp.path(),
                env: &env,
                home: Some(tmp.path()),
                platform_override: Some(InstallPlatform::Linux),
                spawn_override: Some(&spawn_ok),
            },
            &mut out,
            &mut err,
        );
        assert_eq!(res.exit_code, 0);
        assert!(err.is_empty());
        let parsed: Value = serde_json::from_slice(&out).unwrap();
        assert_eq!(parsed["ok"], true);
        assert_eq!(parsed["installed"], true);
        assert_eq!(parsed["executed"], true);
        assert_eq!(parsed["version"], "herdr 0.9.5");
        assert!(parsed["path"]
            .as_str()
            .unwrap()
            .ends_with("/.local/bin/herdr"));

        // 2. Non-zero exit from curl/sh returns exit 1 with actionable error.
        let tmp_fail = tempdir().unwrap();
        let env_fail = base_env(tmp_fail.path(), &tmp_fail.path().join("empty-bin"));
        let spawn_fail =
            |_p: &str,
             _a: &[String],
             cwd: &Path,
             _e: &BTreeMap<String, String>,
             _t: u64|
             -> ExecResult { fake_exec(127, "", "sh: 1: curl: not found\n", cwd) };
        let mut f_out = Vec::new();
        let mut f_err = Vec::new();
        let f_res = run_install_tool(
            &InstallToolOptions {
                tool: Some("herdr"),
                dry_run: false,
                json: false,
                cwd: tmp_fail.path(),
                env: &env_fail,
                home: Some(tmp_fail.path()),
                platform_override: Some(InstallPlatform::Linux),
                spawn_override: Some(&spawn_fail),
            },
            &mut f_out,
            &mut f_err,
        );
        assert_eq!(f_res.exit_code, 1);
        assert!(!f_res.ok);
        assert!(f_res.executed);
        let stderr_s = String::from_utf8(f_err).unwrap();
        assert!(stderr_s.contains("curl"), "stderr={stderr_s}");
        assert!(
            stderr_s.contains(HERDR_UNIX_INSTALL_COMMAND),
            "stderr={stderr_s}"
        );

        // 3. Installer exits 0 but binary is still missing -> exit 1 with actionable error JSON.
        let spawn_noop = |_p: &str,
                          _a: &[String],
                          cwd: &Path,
                          _e: &BTreeMap<String, String>,
                          _t: u64|
         -> ExecResult { fake_exec(0, "", "", cwd) };
        let mut m_out = Vec::new();
        let mut m_err = Vec::new();
        let m_res = run_install_tool(
            &InstallToolOptions {
                tool: Some("herdr"),
                dry_run: false,
                json: true,
                cwd: tmp_fail.path(),
                env: &env_fail,
                home: Some(tmp_fail.path()),
                platform_override: Some(InstallPlatform::Linux),
                spawn_override: Some(&spawn_noop),
            },
            &mut m_out,
            &mut m_err,
        );
        assert_eq!(m_res.exit_code, 1);
        assert!(m_err.is_empty());
        let m_json: Value = serde_json::from_slice(&m_out).unwrap();
        assert_eq!(m_json["ok"], false);
        assert_eq!(m_json["installed"], false);
        assert_eq!(m_json["executed"], true);
        assert!(m_json["error"].as_str().unwrap().contains("not found"));
    }
}
