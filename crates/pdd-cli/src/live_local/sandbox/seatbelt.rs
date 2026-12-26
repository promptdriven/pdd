// Prompt: prompts/cli/live-local-sandbox.prompt.md

//! Real macOS Seatbelt (`sandbox-exec -p <profile>`) throwaway OS sandbox backend.
//!
//! Enforces strict deny-default isolation:
//! - Denies all reads/writes/metadata to real `$HOME`, `~/.ssh`, `~/.aws`, `~/.config`,
//!   `~/Library/Keychains`, real repo checkout, `/var/run/docker.sock`, and host sockets
//! - Scopes `process-exec` to approved system/toolchain/work subpaths (NOT blanket allow)
//!   and denies `/usr/bin/open`, `/bin/launchctl`, `osascript`, `security`, `ssh*`, `pbcopy`/`pbpaste`
//! - Denies LaunchServices, launchd, Keychain, SecurityServer, Pasteboard, WindowServer Mach lookups
//! - Grants read-write ONLY to disposable leaf dirs (`w`, `h`, `t`, `r`) — NEVER `sandbox_root` itself!
//! - Grants read-only access to `e.json` (endpoints map) and `s/` (UDS proxy dir)
//! - Allows `signal` & `process-info*` strictly within `same-sandbox` so sandboxed `program`
//!   spawn cleanup traps terminate their own child processes cleanly
//! - Passes SBPL profile inline via `-p` (no writable `policy.sb` file inside `sandbox_root`)

use pdd_infra::subprocess::{run_prepared_command, ExecResult};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Parameters used to render a per-run macOS Seatbelt (`.sb`) profile.
#[derive(Debug, Clone)]
pub struct SeatbeltPolicy<'a> {
    pub sandbox_root: &'a Path,
    pub real_home: &'a Path,
    pub real_repo_root: &'a Path,
    pub proxy_port: Option<u16>,
    pub allowed_local_ports: &'a [u16],
    pub allowed_bind_ports: &'a [u16],
    pub extra_ro_tool_dirs: &'a [PathBuf],
}

fn sbpl_escape(path: &Path) -> String {
    let raw = path.to_string_lossy();
    raw.replace('\\', "\\\\").replace('"', "\\\"")
}

/// Render the fail-closed SBPL policy for macOS `sandbox-exec`.
pub fn render_seatbelt_profile(policy: &SeatbeltPolicy<'_>) -> String {
    let root_raw = policy.sandbox_root.to_path_buf();
    let root_canon = fs::canonicalize(&root_raw).unwrap_or_else(|_| root_raw.clone());
    let home_raw = policy.real_home.to_path_buf();
    let home_canon = fs::canonicalize(&home_raw).unwrap_or_else(|_| home_raw.clone());
    let repo_raw = policy.real_repo_root.to_path_buf();
    let repo_canon = fs::canonicalize(&repo_raw).unwrap_or_else(|_| repo_raw.clone());

    let mut safe_extra_dirs: Vec<PathBuf> = Vec::new();
    for dir in policy.extra_ro_tool_dirs {
        let dir_canon = fs::canonicalize(dir).unwrap_or_else(|_| dir.clone());
        if dir_canon.starts_with(&home_canon) || dir_canon.starts_with(&repo_canon) {
            continue;
        }
        safe_extra_dirs.push(dir.clone());
        if dir_canon != *dir {
            safe_extra_dirs.push(dir_canon);
        }
    }

    let exec_sys_dirs = [
        "/System",
        "/usr",
        "/bin",
        "/sbin",
        "/opt/homebrew",
        "/Library/Developer",
        "/Library/Frameworks",
        "/private/var/db",
    ];

    let mut sb = String::new();
    sb.push_str("(version 1)\n");
    sb.push_str("(deny default)\n");
    sb.push_str("(allow process-fork)\n");
    sb.push_str("(allow process-info* (target same-sandbox))\n");
    sb.push_str("(allow signal (target same-sandbox))\n");
    sb.push_str("(allow sysctl-read)\n");
    sb.push_str("(allow file-read-metadata)\n");
    sb.push_str("(allow file-ioctl (literal \"/dev/null\") (literal \"/dev/tty\"))\n");

    // Scoped process-exec strictly limited to approved system/toolchain/disposable-work paths.
    sb.push_str("(allow process-exec\n");
    for exec_dir in exec_sys_dirs {
        sb.push_str(&format!("  (subpath \"{exec_dir}\")\n"));
    }
    sb.push_str(&format!(
        "  (subpath \"{}\")\n",
        sbpl_escape(&root_raw.join("w"))
    ));
    sb.push_str(&format!(
        "  (subpath \"{}\")\n",
        sbpl_escape(&root_canon.join("w"))
    ));
    for dir in &safe_extra_dirs {
        sb.push_str(&format!("  (subpath \"{}\")\n", sbpl_escape(dir)));
    }
    sb.push_str(")\n");

    // Modern macOS dyld requires `file-map-executable` on system/toolchain/work subpaths under `(deny default)`.
    sb.push_str("(allow file-map-executable\n");
    for exec_dir in exec_sys_dirs {
        sb.push_str(&format!("  (subpath \"{exec_dir}\")\n"));
    }
    sb.push_str(&format!(
        "  (subpath \"{}\")\n",
        sbpl_escape(&root_raw.join("w"))
    ));
    sb.push_str(&format!(
        "  (subpath \"{}\")\n",
        sbpl_escape(&root_canon.join("w"))
    ));
    for dir in &safe_extra_dirs {
        sb.push_str(&format!("  (subpath \"{}\")\n", sbpl_escape(dir)));
    }
    sb.push_str(")\n");

    // Read-only system libraries, toolchains, endpoints map (`e.json`), UDS dir (`s`), and validated host tool dirs.
    sb.push_str("(allow file-read*\n");
    sb.push_str("  (literal \"/\")\n");
    sb.push_str("  (literal \"/dev/null\")\n");
    sb.push_str("  (literal \"/dev/zero\")\n");
    sb.push_str("  (literal \"/dev/random\")\n");
    sb.push_str("  (literal \"/dev/urandom\")\n");
    sb.push_str("  (literal \"/dev/tty\")\n");
    for sys_dir in [
        "/System",
        "/usr/lib",
        "/usr/bin",
        "/usr/sbin",
        "/usr/share",
        "/usr/local",
        "/bin",
        "/sbin",
        "/opt/homebrew",
        "/Library/Developer",
        "/Library/Frameworks",
        "/private/etc",
        "/etc",
        "/private/var/db",
        "/var/db",
    ] {
        sb.push_str(&format!("  (subpath \"{sys_dir}\")\n"));
    }
    // Read-only endpoints map `e.json` and proxy UDS dir `s` — NEVER writable!
    sb.push_str(&format!(
        "  (literal \"{}\")\n",
        sbpl_escape(&root_raw.join("e.json"))
    ));
    sb.push_str(&format!(
        "  (literal \"{}\")\n",
        sbpl_escape(&root_canon.join("e.json"))
    ));
    sb.push_str(&format!(
        "  (subpath \"{}\")\n",
        sbpl_escape(&root_raw.join("s"))
    ));
    sb.push_str(&format!(
        "  (subpath \"{}\")\n",
        sbpl_escape(&root_canon.join("s"))
    ));
    for dir in &safe_extra_dirs {
        sb.push_str(&format!("  (subpath \"{}\")\n", sbpl_escape(dir)));
    }
    sb.push_str(")\n");

    // Explicitly deny macOS desktop/LaunchServices/launchctl/keychain escape binaries.
    sb.push_str("(deny process-exec\n");
    for blocked_bin in [
        "/usr/bin/open",
        "/bin/launchctl",
        "/usr/bin/osascript",
        "/usr/bin/security",
        "/usr/bin/ssh",
        "/usr/bin/ssh-add",
        "/usr/bin/ssh-agent",
        "/usr/bin/pbcopy",
        "/usr/bin/pbpaste",
    ] {
        sb.push_str(&format!("  (literal \"{blocked_bin}\")\n"));
    }
    sb.push_str(")\n");

    // Minimal Mach lookup; explicitly deny LaunchServices, launchd, Keychain, SecurityServer.
    sb.push_str("(allow mach-lookup (global-name \"com.apple.system.logger\"))\n");
    sb.push_str("(deny mach-lookup\n");
    for mach in [
        "com.apple.lsd.mapdb",
        "com.apple.lsd.modifydb",
        "com.apple.coreservices.launchservicesd",
        "com.apple.xpc.launchd",
        "com.apple.xpc.launchd.domain.user",
        "com.apple.SecurityServer",
        "com.apple.securityd",
        "com.apple.securityd.xpc",
        "com.apple.pasteboard.1",
        "com.apple.windowserver.active",
    ] {
        sb.push_str(&format!("  (global-name \"{mach}\")\n"));
    }
    sb.push_str(")\n");

    // Read-write STRICTLY inside disposable leaf directories (`w`, `h`, `t`, `r`) + /dev/null.
    // NEVER grant file-write* on `sandbox_root` itself or `e.json`!
    sb.push_str("(allow file-read* file-write*\n");
    for rw_leaf in ["w", "h", "t", "r"] {
        sb.push_str(&format!(
            "  (subpath \"{}\")\n",
            sbpl_escape(&root_raw.join(rw_leaf))
        ));
        sb.push_str(&format!(
            "  (subpath \"{}\")\n",
            sbpl_escape(&root_canon.join(rw_leaf))
        ));
    }
    for dev in [
        "/dev/null",
        "/dev/zero",
        "/dev/random",
        "/dev/urandom",
        "/dev/tty",
    ] {
        sb.push_str(&format!("  (literal \"{dev}\")\n"));
    }
    sb.push_str(")\n");

    // Hard deny real $HOME, real repo checkout, Docker socket, and host IPC sockets.
    sb.push_str("(deny file-read* file-write* file-read-metadata\n");
    sb.push_str(&format!("  (subpath \"{}\")\n", sbpl_escape(&home_raw)));
    sb.push_str(&format!("  (subpath \"{}\")\n", sbpl_escape(&home_canon)));
    sb.push_str(&format!("  (subpath \"{}\")\n", sbpl_escape(&repo_raw)));
    sb.push_str(&format!("  (subpath \"{}\")\n", sbpl_escape(&repo_canon)));
    sb.push_str("  (literal \"/var/run/docker.sock\")\n");
    sb.push_str("  (literal \"/private/var/run/docker.sock\")\n");
    sb.push_str("  (regex #\"^(/private)?/tmp/tmux-.*\")\n");
    sb.push_str("  (regex #\"^(/private)?/tmp/herdr-.*\")\n");
    sb.push_str("  (regex #\"^(/private)?/tmp/pdd-hc-.*\")\n");
    sb.push_str(")\n");

    // Network: deny everything by default; permit ONLY run-local UDS, PDD proxy/spawn ports,
    // and loopback bind/accept strictly for declared sandboxed `program` spawn ports.
    sb.push_str("(deny network*)\n");
    sb.push_str("(allow network-outbound\n");
    sb.push_str(&format!(
        "  (remote unix-socket (subpath \"{}\"))\n",
        sbpl_escape(&root_raw.join("s"))
    ));
    sb.push_str(&format!(
        "  (remote unix-socket (subpath \"{}\"))\n",
        sbpl_escape(&root_canon.join("s"))
    ));
    if let Some(port) = policy.proxy_port {
        sb.push_str(&format!("  (remote ip \"localhost:{port}\")\n"));
    }
    for &port in policy.allowed_local_ports {
        sb.push_str(&format!("  (remote ip \"localhost:{port}\")\n"));
    }
    let safe_bind_ports: Vec<u16> = policy
        .allowed_bind_ports
        .iter()
        .copied()
        .filter(|&p| !crate::live_local::spawns::is_forbidden_program_spawn_port(p))
        .collect();
    for &port in &safe_bind_ports {
        sb.push_str(&format!("  (remote ip \"localhost:{port}\")\n"));
    }
    sb.push_str(")\n");

    if !safe_bind_ports.is_empty() {
        sb.push_str("(allow network-bind\n");
        for &port in &safe_bind_ports {
            sb.push_str(&format!("  (local ip \"localhost:{port}\")\n"));
        }
        sb.push_str(")\n");
        sb.push_str("(allow network-inbound\n");
        for &port in &safe_bind_ports {
            sb.push_str(&format!("  (local ip \"localhost:{port}\")\n"));
        }
        sb.push_str(")\n");
    }
    sb
}

/// Run a command inside macOS `sandbox-exec -p <profile>` (inline profile, zero writable policy file).
pub fn run_in_seatbelt(
    policy: &SeatbeltPolicy<'_>,
    work_dir: &Path,
    program: &str,
    args: &[String],
    clean_env: &BTreeMap<String, String>,
    timeout_ms: u64,
) -> Result<ExecResult, String> {
    run_in_seatbelt_with_stdin(policy, work_dir, program, args, clean_env, None, timeout_ms)
}

/// Run a command inside macOS `sandbox-exec -p <profile>` with optional stdin bytes.
pub fn run_in_seatbelt_with_stdin(
    policy: &SeatbeltPolicy<'_>,
    work_dir: &Path,
    program: &str,
    args: &[String],
    clean_env: &BTreeMap<String, String>,
    stdin_bytes: Option<&[u8]>,
    timeout_ms: u64,
) -> Result<ExecResult, String> {
    let profile_text = render_seatbelt_profile(policy);
    let mut cmd = Command::new("/usr/bin/sandbox-exec");
    cmd.arg("-p")
        .arg(&profile_text)
        .arg("--")
        .arg(program)
        .args(args)
        .current_dir(work_dir)
        .env_clear()
        .envs(clean_env);
    Ok(run_prepared_command(cmd, stdin_bytes, timeout_ms))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn seatbelt_profile_scopes_exec_denies_launchctl_allows_ro_endpoints_and_same_sandbox_signal() {
        let policy = SeatbeltPolicy {
            sandbox_root: Path::new("/tmp/pdd-abc123"),
            real_home: Path::new("/Users/alice"),
            real_repo_root: Path::new("/Users/alice/code/app"),
            proxy_port: Some(41234),
            allowed_local_ports: &[45678],
            allowed_bind_ports: &[18080],
            extra_ro_tool_dirs: &[],
        };
        let sb = render_seatbelt_profile(&policy);
        assert!(sb.contains("(deny default)"));
        assert!(!sb.contains("(allow process-exec)\n"));
        assert!(sb.contains("(allow process-exec\n"));
        assert!(sb.contains("(allow process-info* (target same-sandbox))"));
        assert!(sb.contains("(allow signal (target same-sandbox))"));
        assert!(sb.contains("(literal \"/usr/bin/open\")"));
        assert!(sb.contains("(literal \"/bin/launchctl\")"));
        assert!(sb.contains("(literal \"/tmp/pdd-abc123/e.json\")"));
        assert!(!sb.contains("(allow file-read* file-write*\n  (subpath \"/tmp/pdd-abc123\")"));
        assert!(sb.contains("(subpath \"/tmp/pdd-abc123/w\")"));
        assert!(sb.contains("(subpath \"/tmp/pdd-abc123/r\")"));
        assert!(sb.contains("(allow network-bind\n  (local ip \"localhost:18080\")"));
    }
}
