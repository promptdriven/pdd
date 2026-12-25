// Prompt: prompts/cli/cli-update.prompt.md

//! Optional companion tool installer (`pdd install <tool> [--yes] [--dry-run] [--json]`).

use crate::install::path_diag::ProbeSpawnFn;
use crate::skills::find_executable_in_dir;
use pdd_infra::subprocess::{run_direct_command, ExecResult};
use serde::Serialize;
use std::collections::BTreeMap;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};

pub const SUPPORTED_TOOLS: &[&str] = &["herdr"];
pub const HERDR_UNIX_INSTALL_COMMAND: &str = r#"(set -eu; tmp=$(mktemp); trap 'rm -f "$tmp"' EXIT; curl -fsSL https://herdr.dev/install.sh -o "$tmp"; sh "$tmp")"#;
pub const HERDR_WINDOWS_INSTALL_SCRIPT: &str = r#"$ErrorActionPreference = 'Stop'; $tmp = [System.IO.Path]::Combine([System.IO.Path]::GetTempPath(), "herdr-install-$([guid]::NewGuid()).ps1"); try { Invoke-WebRequest -UseBasicParsing -Uri 'https://herdr.dev/install.ps1' -OutFile $tmp; & $tmp; if ($LASTEXITCODE) { exit $LASTEXITCODE } } finally { Remove-Item -Force -ErrorAction SilentlyContinue $tmp }"#;
pub const HERDR_WINDOWS_INSTALL_COMMAND: &str = r#"powershell -NoProfile -ExecutionPolicy Bypass -c "$ErrorActionPreference = 'Stop'; $tmp = [System.IO.Path]::Combine([System.IO.Path]::GetTempPath(), \"herdr-install-$([guid]::NewGuid()).ps1\"); try { Invoke-WebRequest -UseBasicParsing -Uri 'https://herdr.dev/install.ps1' -OutFile $tmp; & $tmp; if ($LASTEXITCODE) { exit $LASTEXITCODE } } finally { Remove-Item -Force -ErrorAction SilentlyContinue $tmp }""#;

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
                    "-NoProfile".to_string(),
                    "-ExecutionPolicy".to_string(),
                    "Bypass".to_string(),
                    "-c".to_string(),
                    HERDR_WINDOWS_INSTALL_SCRIPT.to_string(),
                ],
            ),
        }
    }
}

pub struct InstallToolOptions<'a> {
    pub tool: Option<&'a str>,
    pub dry_run: bool,
    pub json: bool,
    pub yes: bool,
    pub interactive: bool,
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
    installed: bool,
    executed: bool,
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

fn env_get_ci<'a>(env: &'a BTreeMap<String, String>, key: &str) -> Option<&'a str> {
    env.get(key)
        .or_else(|| {
            env.iter()
                .find(|(k, _)| k.eq_ignore_ascii_case(key))
                .map(|(_, v)| v)
        })
        .map(String::as_str)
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
    for key in ["HOME", "USERPROFILE"] {
        if let Some(h) = env_get_ci(env, key).map(str::trim) {
            if !h.is_empty() && Path::new(h).is_absolute() {
                return Some(PathBuf::from(h));
            }
        }
    }
    dirs::home_dir()
}

fn find_herdr_binary_in(
    env: &BTreeMap<String, String>,
    home: Option<&Path>,
    is_windows: bool,
) -> Option<FoundBinary> {
    let pathext = env_get_ci(env, "PATHEXT");
    if let Some(path_val) = env_get_ci(env, "PATH") {
        for folder in std::env::split_paths(path_val) {
            if folder.as_os_str().is_empty() {
                continue;
            }
            if let Some(path) = find_executable_in_dir(&folder, "herdr", pathext, is_windows) {
                return Some(FoundBinary {
                    path,
                    on_path: true,
                });
            }
        }
    }
    if let Some(home_dir) = resolve_home_dir(env, home) {
        let local_bin = home_dir.join(".local").join("bin");
        if let Some(path) = find_executable_in_dir(&local_bin, "herdr", pathext, is_windows) {
            return Some(FoundBinary {
                path,
                on_path: false,
            });
        }
    }
    None
}

/// Locate `herdr` on `PATH` (handling Windows `.exe`/`.cmd` via `PATHEXT`) or under
/// `~/.local/bin` (`herdr` / `herdr.exe`) without spawning the binary.
pub fn find_herdr_binary(env: &BTreeMap<String, String>) -> Option<PathBuf> {
    find_herdr_binary_in(env, None, cfg!(windows)).map(|found| found.path)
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
            installed: false,
            executed: false,
            supported_tools: SUPPORTED_TOOLS,
            platform: platform.as_str(),
            error: &message,
        };
        write_json_line(stdout, &payload);
    } else {
        let _ = writeln!(stderr, "pdd install: {message}");
        let _ = writeln!(
            stderr,
            "Usage: pdd install <tool> [--yes] [--dry-run] [--json]"
        );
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

/// Returns true when the `CI` environment variable is present and non-empty
/// (including whitespace-only strings).
pub fn is_ci_env(env: &BTreeMap<String, String>) -> bool {
    env_get_ci(env, "CI").is_some_and(|v| !v.is_empty())
}

/// Run `pdd install <tool> [--yes] [--dry-run] [--json]`.
pub fn run_install_tool(
    opts: &InstallToolOptions<'_>,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
) -> InstallToolOutcome {
    let is_ci = is_ci_env(opts.env);
    if opts.interactive && !is_ci && !opts.yes && !opts.dry_run && !opts.json {
        let stdin = io::stdin();
        let locked = stdin.lock();
        run_install_tool_with_stdin(opts, locked, stdout, stderr)
    } else {
        run_install_tool_with_stdin(opts, io::empty(), stdout, stderr)
    }
}

/// Run `pdd install <tool> [--yes] [--dry-run] [--json]` with an explicit `stdin` reader
/// for interactive `[y/N]` confirmation.
pub fn run_install_tool_with_stdin<R: BufRead, WOut: Write, WErr: Write>(
    opts: &InstallToolOptions<'_>,
    mut stdin: R,
    stdout: &mut WOut,
    stderr: &mut WErr,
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
    let existing = find_herdr_binary_in(opts.env, opts.home, platform.is_windows());

    if let Some(found) = existing {
        let path_str = found.path.to_string_lossy().into_owned();
        // `--dry-run` MUST NEVER execute `herdr --version` (or any other binary).
        let version = if opts.dry_run {
            None
        } else {
            probe_herdr_version(&found.path, opts.cwd, opts.env, spawn)
        };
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
                if platform.is_windows() {
                    let _ = writeln!(
                        stdout,
                        "Command (run from Command Prompt / cmd.exe): {command}"
                    );
                } else {
                    let _ = writeln!(stdout, "Command: {command}");
                }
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
            if platform.is_windows() {
                let _ = writeln!(
                    stdout,
                    "Command (run from Command Prompt / cmd.exe): {command}"
                );
            } else {
                let _ = writeln!(stdout, "Command: {command}");
            }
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

    let is_ci = is_ci_env(opts.env);
    if !opts.yes {
        if opts.interactive && !is_ci && !opts.json {
            if platform.is_windows() {
                let _ = writeln!(
                    stdout,
                    "This will download and run the herdr installer (Command Prompt / cmd.exe):"
                );
            } else {
                let _ = writeln!(stdout, "This will download and run the herdr installer:");
            }
            let _ = writeln!(stdout, "  {command}");
            let _ = write!(stdout, "Run installer? [y/N] ");
            let _ = stdout.flush();
            let mut reply = String::new();
            let consented = stdin.read_line(&mut reply).ok().is_some_and(|n| {
                n > 0 && matches!(reply.trim().to_ascii_lowercase().as_str(), "y" | "yes")
            });
            if !consented {
                let _ = writeln!(stdout, "Canceled. herdr was not installed.");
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
        } else {
            let err_msg = "Confirmation required to download and run the herdr installer without an interactive prompt. Re-run interactively, pass --yes to proceed, or pass --dry-run to preview the command.".to_string();
            if opts.json {
                let payload = InstallToolJsonFailure {
                    ok: false,
                    tool: "herdr",
                    installed: false,
                    version: None,
                    path: None,
                    platform: platform.as_str(),
                    command,
                    executed: false,
                    error: &err_msg,
                };
                write_json_line(stdout, &payload);
            } else {
                let _ = writeln!(
                    stderr,
                    "pdd install herdr: confirmation required to download and run the herdr installer in non-interactive mode."
                );
                if platform.is_windows() {
                    let _ = writeln!(
                        stderr,
                        "Re-run interactively, pass --yes to proceed, or pass --dry-run to preview the Command Prompt (cmd.exe) command:"
                    );
                } else {
                    let _ = writeln!(
                        stderr,
                        "Re-run interactively, pass --yes to proceed, or pass --dry-run to preview the command:"
                    );
                }
                let _ = writeln!(stderr, "  {command}");
            }
            return InstallToolOutcome {
                exit_code: 2,
                ok: false,
                tool: Some("herdr".to_string()),
                installed: false,
                version: None,
                path: None,
                platform: platform.as_str(),
                command: Some(command.to_string()),
                executed: false,
                error: Some(err_msg),
            };
        }
    }

    if !opts.json {
        if platform.is_windows() {
            let _ = writeln!(
                stdout,
                "Installing herdr using (Command Prompt / cmd.exe): {command}"
            );
        } else {
            let _ = writeln!(stdout, "Installing herdr using: {command}");
        }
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
            if platform.is_windows() {
                let _ = writeln!(
                    stderr,
                    "Retry manually from Command Prompt (cmd.exe) with: {command}"
                );
            } else {
                let _ = writeln!(stderr, "Retry manually with: {command}");
            }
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

    let Some(installed) = find_herdr_binary_in(opts.env, opts.home, platform.is_windows()) else {
        let err_msg = if platform.is_windows() {
            "installer completed, but `herdr` was not found on PATH or ~/.local/bin. Open a new shell or add its install folder to PATH.".to_string()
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
            if platform.is_windows() {
                let _ = writeln!(
                    stderr,
                    "Retry manually from Command Prompt (cmd.exe) with: {command}"
                );
            } else {
                let _ = writeln!(stderr, "Retry manually with: {command}");
            }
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
    #[cfg(unix)]
    use crate::test_executable::write_executable;
    use serde_json::Value;
    use std::fs;
    use std::io::Cursor;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use tempfile::tempdir;

    #[cfg(unix)]
    fn write_mock_herdr(dir: &Path, version_output: &str) -> PathBuf {
        let bin = dir.join("herdr");
        write_executable(&bin, format!("#!/bin/sh\necho '{version_output}'\n"), 0o755);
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
                    yes: false,
                    interactive: false,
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
                    yes: false,
                    interactive: false,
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
                    yes: false,
                    interactive: false,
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
                yes: false,
                interactive: false,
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

        // Also detect ~/.local/bin/herdr when PATH is empty, including with --dry-run --json,
        // without spawning `herdr --version` during --dry-run.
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
                yes: false,
                interactive: false,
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
        assert_eq!(parsed["version"], Value::Null);
        assert_eq!(parsed["path"], bin2.to_string_lossy().as_ref());
        assert_eq!(parsed["command"], HERDR_UNIX_INSTALL_COMMAND);
    }

    #[cfg(unix)]
    #[test]
    fn dry_run_never_spawns_existing_herdr_on_path_or_local_bin() {
        let tmp = tempdir().unwrap();
        let sentinel_path = tmp.path().join("herdr-spawned.sentinel");
        let spy_script = format!(
            "#!/bin/sh\necho spawned > '{}'\necho 'herdr 9.9.9'\n",
            sentinel_path.display()
        );

        // 1. Existing herdr on PATH: --dry-run must NOT spawn it.
        let path_dir = tmp.path().join("path-bin");
        let path_herdr = path_dir.join("herdr");
        write_executable(&path_herdr, &spy_script, 0o755);

        let env_path = base_env(tmp.path(), &path_dir);
        let mut out1 = Vec::new();
        let mut err1 = Vec::new();
        let res1 = run_install_tool(
            &InstallToolOptions {
                tool: Some("herdr"),
                dry_run: true,
                json: true,
                yes: false,
                interactive: false,
                cwd: tmp.path(),
                env: &env_path,
                home: Some(tmp.path()),
                platform_override: Some(InstallPlatform::Linux),
                spawn_override: None,
            },
            &mut out1,
            &mut err1,
        );
        assert_eq!(res1.exit_code, 0);
        assert!(res1.installed);
        assert!(!res1.executed);
        assert!(res1.version.is_none());
        assert_eq!(
            res1.path.as_deref(),
            Some(path_herdr.to_string_lossy().as_ref())
        );
        assert!(
            !sentinel_path.exists(),
            "--dry-run must NEVER spawn herdr on PATH"
        );

        // 2. Existing herdr in ~/.local/bin/herdr: --dry-run must NOT spawn it.
        let home2 = tempdir().unwrap();
        let sentinel2 = tmp.path().join("herdr-local-spawned.sentinel");
        let local_bin = home2.path().join(".local/bin");
        let local_herdr = local_bin.join("herdr");
        write_executable(
            &local_herdr,
            format!(
                "#!/bin/sh\necho spawned > '{}'\necho 'herdr 9.9.9'\n",
                sentinel2.display()
            ),
            0o755,
        );

        let env_local = base_env(home2.path(), &home2.path().join("empty-bin"));
        let mut out2 = Vec::new();
        let mut err2 = Vec::new();
        let res2 = run_install_tool(
            &InstallToolOptions {
                tool: Some("herdr"),
                dry_run: true,
                json: false,
                yes: false,
                interactive: false,
                cwd: home2.path(),
                env: &env_local,
                home: Some(home2.path()),
                platform_override: Some(InstallPlatform::Linux),
                spawn_override: None,
            },
            &mut out2,
            &mut err2,
        );
        assert_eq!(res2.exit_code, 0);
        assert!(res2.installed);
        assert!(!res2.executed);
        assert!(res2.version.is_none());
        assert!(
            !sentinel2.exists(),
            "--dry-run must NEVER spawn ~/.local/bin/herdr"
        );
    }

    #[cfg(unix)]
    #[test]
    fn failing_curl_is_never_masked_by_sh_exit_zero() {
        let tmp = tempdir().unwrap();
        let fake_bin = tmp.path().join("fake-bin");

        // Fake `curl` that fails with HTTP error 22 and writes nothing to `-o <tmp>`.
        let fake_curl = fake_bin.join("curl");
        write_executable(
            &fake_curl,
            "#!/bin/sh\necho 'curl: (22) The requested URL returned error: 500' >&2\nexit 22\n",
            0o755,
        );

        // Put fake_bin ahead of /usr/bin:/bin so `sh`, `mktemp`, `rm` work while `curl` hits our stub.
        let path_env = format!("{}:/usr/bin:/bin", fake_bin.display());
        let mut env = BTreeMap::new();
        env.insert(
            "HOME".to_string(),
            tmp.path().to_string_lossy().into_owned(),
        );
        env.insert("PATH".to_string(), path_env);
        env.insert(
            "TMPDIR".to_string(),
            tmp.path().to_string_lossy().into_owned(),
        );

        let mut out = Vec::new();
        let mut err = Vec::new();
        let res = run_install_tool(
            &InstallToolOptions {
                tool: Some("herdr"),
                dry_run: false,
                json: false,
                yes: true,
                interactive: false,
                cwd: tmp.path(),
                env: &env,
                home: Some(tmp.path()),
                platform_override: Some(InstallPlatform::Linux),
                spawn_override: None,
            },
            &mut out,
            &mut err,
        );
        assert_eq!(
            res.exit_code,
            1,
            "failing curl MUST return non-zero exit (never masked by sh): out={} err={}",
            String::from_utf8_lossy(&out),
            String::from_utf8_lossy(&err)
        );
        assert!(!res.ok);
        assert!(res.executed);
        assert!(!res.installed);
        let err_s = String::from_utf8_lossy(&err);
        assert!(
            err_s.contains("22") || err_s.contains("500"),
            "expected curl exit/error detail in stderr: {err_s}"
        );
        // Verify temp file was cleaned up by EXIT trap (only `fake-bin` remains in tmp).
        let leftovers: Vec<_> = fs::read_dir(tmp.path())
            .unwrap()
            .flatten()
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .collect();
        assert_eq!(leftovers, vec!["fake-bin".to_string()]);
    }

    #[cfg(unix)]
    #[test]
    fn interactive_confirmation_prompts_and_respects_decline_accept_and_yes() {
        let tmp = tempdir().unwrap();
        let empty_path = tmp.path().join("empty-bin");
        let env = base_env(tmp.path(), &empty_path);
        let local_bin = tmp.path().join(".local/bin");

        // 1. Declining ("n\n") skips execution and never invokes spawn.
        let calls = AtomicUsize::new(0);
        let panic_spawn = |_p: &str,
                           _a: &[String],
                           _c: &Path,
                           _e: &BTreeMap<String, String>,
                           _t: u64|
         -> ExecResult {
            calls.fetch_add(1, Ordering::SeqCst);
            panic!("declined confirmation must never invoke installer");
        };
        let mut out_no = Vec::new();
        let mut err_no = Vec::new();
        let res_no = run_install_tool_with_stdin(
            &InstallToolOptions {
                tool: Some("herdr"),
                dry_run: false,
                json: false,
                yes: false,
                interactive: true,
                cwd: tmp.path(),
                env: &env,
                home: Some(tmp.path()),
                platform_override: Some(InstallPlatform::Linux),
                spawn_override: Some(&panic_spawn),
            },
            Cursor::new(b"n\n".to_vec()),
            &mut out_no,
            &mut err_no,
        );
        assert_eq!(res_no.exit_code, 0);
        assert!(res_no.ok);
        assert!(!res_no.executed);
        assert!(!res_no.installed);
        assert_eq!(calls.load(Ordering::SeqCst), 0);
        let out_no_s = String::from_utf8_lossy(&out_no);
        assert!(
            out_no_s.contains(HERDR_UNIX_INSTALL_COMMAND),
            "prompt must show exact command: {out_no_s}"
        );
        assert!(out_no_s.contains("Run installer? [y/N]"), "{out_no_s}");
        assert!(out_no_s.contains("Canceled"), "{out_no_s}");

        // 2. Empty reply (Enter) defaults to No.
        let mut out_empty = Vec::new();
        let mut err_empty = Vec::new();
        let res_empty = run_install_tool_with_stdin(
            &InstallToolOptions {
                tool: Some("herdr"),
                dry_run: false,
                json: false,
                yes: false,
                interactive: true,
                cwd: tmp.path(),
                env: &env,
                home: Some(tmp.path()),
                platform_override: Some(InstallPlatform::Linux),
                spawn_override: Some(&panic_spawn),
            },
            Cursor::new(b"\n".to_vec()),
            &mut out_empty,
            &mut err_empty,
        );
        assert_eq!(res_empty.exit_code, 0);
        assert!(!res_empty.executed);
        assert_eq!(calls.load(Ordering::SeqCst), 0);

        // 3. Accepting ("y\n") executes installer.
        let spawn_install = |program: &str,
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
        let mut out_yes = Vec::new();
        let mut err_yes = Vec::new();
        let res_yes = run_install_tool_with_stdin(
            &InstallToolOptions {
                tool: Some("herdr"),
                dry_run: false,
                json: false,
                yes: false,
                interactive: true,
                cwd: tmp.path(),
                env: &env,
                home: Some(tmp.path()),
                platform_override: Some(InstallPlatform::Linux),
                spawn_override: Some(&spawn_install),
            },
            Cursor::new(b"y\n".to_vec()),
            &mut out_yes,
            &mut err_yes,
        );
        assert_eq!(res_yes.exit_code, 0);
        assert!(res_yes.executed);
        assert!(res_yes.installed);

        // 4. `--yes` skips prompt even on interactive TTY (empty stdin still executes).
        let tmp2 = tempdir().unwrap();
        let env2 = base_env(tmp2.path(), &tmp2.path().join("empty-bin"));
        let local_bin2 = tmp2.path().join(".local/bin");
        let spawn_install2 = |program: &str,
                              _args: &[String],
                              cwd: &Path,
                              _env: &BTreeMap<String, String>,
                              _timeout: u64|
         -> ExecResult {
            if program == "sh" {
                let _ = write_mock_herdr(&local_bin2, "herdr 0.9.5");
                fake_exec(0, "installed\n", "", cwd)
            } else {
                fake_exec(0, "herdr 0.9.5\n", "", cwd)
            }
        };
        let mut out_flag = Vec::new();
        let mut err_flag = Vec::new();
        let res_flag = run_install_tool_with_stdin(
            &InstallToolOptions {
                tool: Some("herdr"),
                dry_run: false,
                json: false,
                yes: true,
                interactive: true,
                cwd: tmp2.path(),
                env: &env2,
                home: Some(tmp2.path()),
                platform_override: Some(InstallPlatform::Linux),
                spawn_override: Some(&spawn_install2),
            },
            Cursor::new(Vec::<u8>::new()),
            &mut out_flag,
            &mut err_flag,
        );
        assert_eq!(res_flag.exit_code, 0);
        assert!(res_flag.executed);
        assert!(res_flag.installed);
        assert!(!String::from_utf8_lossy(&out_flag).contains("Run installer? [y/N]"));
    }

    #[test]
    fn find_herdr_binary_detects_path_local_bin_and_windows_extensions() {
        let tmp = tempdir().unwrap();
        let empty = tmp.path().join("empty");
        fs::create_dir_all(&empty).unwrap();

        let env_none = base_env(tmp.path(), &empty);
        assert_eq!(find_herdr_binary(&env_none), None);

        #[cfg(unix)]
        {
            let local_bin = tmp.path().join(".local/bin");
            let local_herdr = write_mock_herdr(&local_bin, "herdr 1.0.0");
            assert_eq!(find_herdr_binary(&env_none), Some(local_herdr.clone()));

            let path_bin = tmp.path().join("path-bin");
            let path_herdr = write_mock_herdr(&path_bin, "herdr 1.0.0");
            let env_path = base_env(tmp.path(), &path_bin);
            assert_eq!(find_herdr_binary(&env_path), Some(path_herdr));
        }

        // Cross-platform Windows `.exe`/`.cmd` detection in both PATH and ~/.local/bin.
        let win_home = tempdir().unwrap();
        let win_local_bin = win_home.path().join(".local/bin");
        fs::create_dir_all(&win_local_bin).unwrap();
        let win_local_exe = win_local_bin.join("herdr.exe");
        fs::write(&win_local_exe, b"MZ").unwrap();

        let mut win_env = BTreeMap::new();
        win_env.insert(
            "USERPROFILE".to_string(),
            win_home.path().to_string_lossy().into_owned(),
        );
        win_env.insert("PATH".to_string(), empty.to_string_lossy().into_owned());
        assert_eq!(
            find_herdr_binary_in(&win_env, None, true).map(|f| f.path),
            Some(win_local_exe)
        );

        let win_path_dir = win_home.path().join("bin");
        fs::create_dir_all(&win_path_dir).unwrap();
        let win_path_cmd = win_path_dir.join("herdr.cmd");
        fs::write(&win_path_cmd, b"@echo off\n").unwrap();
        win_env.insert(
            "PATH".to_string(),
            win_path_dir.to_string_lossy().into_owned(),
        );
        assert_eq!(
            find_herdr_binary_in(&win_env, None, true).map(|f| f.path),
            Some(win_path_cmd)
        );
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
                yes: true,
                interactive: false,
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
                yes: true,
                interactive: false,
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
                yes: true,
                interactive: false,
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

    #[test]
    fn non_interactive_and_json_without_yes_fail_closed_with_zero_spawns() {
        use std::sync::atomic::{AtomicUsize, Ordering};

        let tmp = tempdir().unwrap();
        let empty_bin = tmp.path().join("empty-bin");
        fs::create_dir_all(&empty_bin).unwrap();
        let env = base_env(tmp.path(), &empty_bin);
        let spawns = AtomicUsize::new(0);
        let spawn = |_p: &str,
                     _a: &[String],
                     _cwd: &Path,
                     _e: &BTreeMap<String, String>,
                     _t: u64|
         -> ExecResult {
            spawns.fetch_add(1, Ordering::SeqCst);
            panic!("spawn must never be invoked when consent fails closed")
        };

        // 1. Non-interactive plain without --yes -> exit 2, stderr guidance, 0 spawns.
        let mut out = Vec::new();
        let mut err = Vec::new();
        let res = run_install_tool(
            &InstallToolOptions {
                tool: Some("herdr"),
                dry_run: false,
                json: false,
                yes: false,
                interactive: false,
                cwd: tmp.path(),
                env: &env,
                home: Some(tmp.path()),
                platform_override: Some(InstallPlatform::Linux),
                spawn_override: Some(&spawn),
            },
            &mut out,
            &mut err,
        );
        assert_eq!(res.exit_code, 2);
        assert!(!res.ok);
        assert!(!res.installed);
        assert!(!res.executed);
        assert!(out.is_empty(), "stdout={}", String::from_utf8_lossy(&out));
        let err_s = String::from_utf8(err).unwrap();
        assert!(err_s.contains("--yes"), "stderr={err_s}");
        assert!(err_s.contains("--dry-run"), "stderr={err_s}");
        assert_eq!(spawns.load(Ordering::SeqCst), 0);

        // 2. --json without --yes even on interactive TTY -> exit 2, structured JSON on stdout, empty stderr, 0 spawns.
        let mut j_out = Vec::new();
        let mut j_err = Vec::new();
        let j_res = run_install_tool(
            &InstallToolOptions {
                tool: Some("herdr"),
                dry_run: false,
                json: true,
                yes: false,
                interactive: true,
                cwd: tmp.path(),
                env: &env,
                home: Some(tmp.path()),
                platform_override: Some(InstallPlatform::Linux),
                spawn_override: Some(&spawn),
            },
            &mut j_out,
            &mut j_err,
        );
        assert_eq!(j_res.exit_code, 2);
        assert!(!j_res.ok);
        assert!(!j_res.executed);
        assert!(
            j_err.is_empty(),
            "stderr={}",
            String::from_utf8_lossy(&j_err)
        );
        let parsed: Value = serde_json::from_slice(&j_out).unwrap();
        assert_eq!(parsed["ok"], false);
        assert_eq!(parsed["installed"], false);
        assert_eq!(parsed["executed"], false);
        assert!(parsed["error"].as_str().unwrap().contains("--yes"));
        assert!(parsed["error"].as_str().unwrap().contains("--dry-run"));
        assert_eq!(spawns.load(Ordering::SeqCst), 0);

        // 3. CI=1 with interactive: true and yes: false -> still fails closed with 0 spawns.
        let mut ci_env = env.clone();
        ci_env.insert("CI".to_string(), "1".to_string());
        let mut c_out = Vec::new();
        let mut c_err = Vec::new();
        let c_res = run_install_tool(
            &InstallToolOptions {
                tool: Some("herdr"),
                dry_run: false,
                json: false,
                yes: false,
                interactive: true,
                cwd: tmp.path(),
                env: &ci_env,
                home: Some(tmp.path()),
                platform_override: Some(InstallPlatform::Linux),
                spawn_override: Some(&spawn),
            },
            &mut c_out,
            &mut c_err,
        );
        assert_eq!(c_res.exit_code, 2);
        assert!(!c_res.executed);
        assert_eq!(spawns.load(Ordering::SeqCst), 0);

        // 4. Whitespace-only CI=" " is still non-empty -> must fail closed with exit 2 and 0 spawns!
        let mut ws_ci_env = env.clone();
        ws_ci_env.insert("CI".to_string(), " ".to_string());
        let mut ws_out = Vec::new();
        let mut ws_err = Vec::new();
        let ws_res = run_install_tool_with_stdin(
            &InstallToolOptions {
                tool: Some("herdr"),
                dry_run: false,
                json: false,
                yes: false,
                interactive: true,
                cwd: tmp.path(),
                env: &ws_ci_env,
                home: Some(tmp.path()),
                platform_override: Some(InstallPlatform::Linux),
                spawn_override: Some(&spawn),
            },
            io::Cursor::new(
                b"y
"
                .to_vec(),
            ),
            &mut ws_out,
            &mut ws_err,
        );
        assert_eq!(ws_res.exit_code, 2);
        assert!(!ws_res.executed);
        assert_eq!(spawns.load(Ordering::SeqCst), 0);

        // 5. Windows plain-text dry-run and non-interactive output label the command for cmd.exe.
        let mut win_out = Vec::new();
        let mut win_err = Vec::new();
        let win_dry = run_install_tool(
            &InstallToolOptions {
                tool: Some("herdr"),
                dry_run: true,
                json: false,
                yes: false,
                interactive: false,
                cwd: tmp.path(),
                env: &env,
                home: Some(tmp.path()),
                platform_override: Some(InstallPlatform::Windows),
                spawn_override: Some(&spawn),
            },
            &mut win_out,
            &mut win_err,
        );
        assert_eq!(win_dry.exit_code, 0);
        let win_stdout = String::from_utf8(win_out).unwrap();
        assert!(
            win_stdout.contains("Command Prompt / cmd.exe"),
            "Windows dry-run must state cmd.exe: {win_stdout}"
        );

        // Windows already-installed dry-run and successful --yes install also label cmd.exe.
        let win_bin = tmp.path().join("win-bin");
        fs::create_dir_all(&win_bin).unwrap();
        fs::write(win_bin.join("herdr.exe"), b"stub").unwrap();
        let mut win_installed_env = env.clone();
        win_installed_env.insert("PATH".to_string(), win_bin.to_string_lossy().into_owned());
        let mut win_inst_dry_out = Vec::new();
        let mut win_inst_dry_err = Vec::new();
        let win_inst_dry = run_install_tool(
            &InstallToolOptions {
                tool: Some("herdr"),
                dry_run: true,
                json: false,
                yes: false,
                interactive: false,
                cwd: tmp.path(),
                env: &win_installed_env,
                home: Some(tmp.path()),
                platform_override: Some(InstallPlatform::Windows),
                spawn_override: Some(&spawn),
            },
            &mut win_inst_dry_out,
            &mut win_inst_dry_err,
        );
        assert_eq!(win_inst_dry.exit_code, 0);
        let win_inst_dry_str = String::from_utf8(win_inst_dry_out).unwrap();
        assert!(
            win_inst_dry_str.contains("Command Prompt / cmd.exe"),
            "Windows installed dry-run must state cmd.exe: {win_inst_dry_str}"
        );

        let win_install_home = tmp.path().join("win-home");
        fs::create_dir_all(&win_install_home).unwrap();
        let win_spawn = move |_prog: &str,
                              _args: &[String],
                              _cwd: &Path,
                              _env: &BTreeMap<String, String>,
                              _timeout: u64| {
            let local_bin = win_install_home.join(".local").join("bin");
            let _ = fs::create_dir_all(&local_bin);
            let _ = fs::write(local_bin.join("herdr.exe"), b"stub");
            let host_env = pdd_infra::subprocess::current_env_map();
            #[cfg(windows)]
            {
                run_direct_command(
                    "cmd",
                    &["/C".to_string(), "echo herdr 1.0.0".to_string()],
                    _cwd,
                    &host_env,
                    _timeout,
                )
            }
            #[cfg(not(windows))]
            {
                run_direct_command(
                    "sh",
                    &["-c".to_string(), "echo herdr 1.0.0".to_string()],
                    _cwd,
                    &host_env,
                    _timeout,
                )
            }
        };
        let mut win_yes_out = Vec::new();
        let mut win_yes_err = Vec::new();
        let win_yes = run_install_tool(
            &InstallToolOptions {
                tool: Some("herdr"),
                dry_run: false,
                json: false,
                yes: true,
                interactive: false,
                cwd: tmp.path(),
                env: &env,
                home: Some(&tmp.path().join("win-home")),
                platform_override: Some(InstallPlatform::Windows),
                spawn_override: Some(&win_spawn),
            },
            &mut win_yes_out,
            &mut win_yes_err,
        );
        assert_eq!(win_yes.exit_code, 0);
        let win_yes_str = String::from_utf8(win_yes_out).unwrap();
        assert!(
            win_yes_str.contains("Command Prompt / cmd.exe"),
            "Windows --yes install output must state cmd.exe: {win_yes_str}"
        );
    }
}
