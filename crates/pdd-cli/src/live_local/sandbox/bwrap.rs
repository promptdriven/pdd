// Prompt: prompts/cli/live-local-sandbox.prompt.md

//! Real Linux Bubblewrap (`bwrap`) sandbox backend.
//!
//! Isolates mount, network, PID, IPC, and UTS namespaces (`--unshare-net`,
//! `--unshare-pid`, `--unshare-ipc`, `--unshare-uts`, `--die-with-parent`),
//! constructs a minimal read-only root without host `$HOME`, `~/.ssh`,
//! `~/.aws`, `/var/run/docker.sock`, `/etc/shadow`, or host `/tmp` sockets,
//! and binds ONLY the disposable repo copy, empty scratch home, report dir,
//! read-only endpoint map, and run-private proxy Unix sockets.

use super::docker::validate_safe_container_ro_mount;
use super::workspace::DisposableWorkspace;
use pdd_infra::subprocess::{run_prepared_command, ExecResult};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Configuration for executing a command inside Linux `bwrap`.
#[derive(Debug, Clone)]
pub struct BwrapConfig<'a> {
    pub bwrap_bin: &'a Path,
    pub workspace: &'a DisposableWorkspace,
    pub extra_ro_dirs: &'a [PathBuf],
    pub real_home: &'a Path,
    pub real_repo_root: &'a Path,
}

fn push_system_mount(args: &mut Vec<String>, path: &str) {
    let p = Path::new(path);
    let Ok(meta) = fs::symlink_metadata(p) else {
        return;
    };
    if meta.file_type().is_symlink() {
        if let Ok(target) = fs::read_link(p) {
            args.push("--symlink".to_string());
            args.push(target.to_string_lossy().into_owned());
            args.push(path.to_string());
        }
    } else if meta.is_dir() {
        args.push("--ro-bind".to_string());
        args.push(path.to_string());
        args.push(path.to_string());
    }
}

/// Build the full `bwrap` argument vector for a sandboxed command.
fn sanitize_bwrap_rel_cwd(rel_cwd: Option<&str>) -> String {
    let Some(raw) = rel_cwd else {
        return "/work".to_string();
    };
    let trimmed = raw.trim();
    if trimmed.is_empty() || trimmed == "." {
        return "/work".to_string();
    }
    if trimmed.starts_with('/')
        || trimmed.contains('\\')
        || trimmed.contains('\0')
        || trimmed
            .split('/')
            .any(|s| s.is_empty() || s == "." || s == "..")
    {
        return "/work".to_string();
    }
    format!("/work/{trimmed}")
}

pub fn build_bwrap_args(
    cfg: &BwrapConfig<'_>,
    program: &str,
    program_args: &[String],
    clean_env: &BTreeMap<String, String>,
) -> Vec<String> {
    build_bwrap_args_with_cwd(cfg, program, program_args, clean_env, None)
}

pub fn build_bwrap_args_with_cwd(
    cfg: &BwrapConfig<'_>,
    program: &str,
    program_args: &[String],
    clean_env: &BTreeMap<String, String>,
    rel_cwd: Option<&str>,
) -> Vec<String> {
    let mut args = vec![
        "--unshare-user".to_string(),
        "--disable-userns".to_string(),
        "--assert-userns-disabled".to_string(),
        "--unshare-net".to_string(),
        "--unshare-pid".to_string(),
        "--unshare-ipc".to_string(),
        "--unshare-uts".to_string(),
        "--die-with-parent".to_string(),
        "--new-session".to_string(),
    ];

    for sys in ["/usr", "/bin", "/sbin", "/lib", "/lib64", "/lib32"] {
        push_system_mount(&mut args, sys);
    }

    // Minimal non-secret /etc entries (explicitly omits /etc/shadow, /etc/gshadow, /etc/ssh).
    args.extend(["--dir".to_string(), "/etc".to_string()]);
    for etc_item in [
        "/etc/alternatives",
        "/etc/ssl",
        "/etc/ca-certificates",
        "/etc/ld.so.cache",
        "/etc/ld.so.conf",
        "/etc/ld.so.conf.d",
        "/etc/passwd",
        "/etc/group",
        "/etc/nsswitch.conf",
        "/etc/gitconfig",
        "/etc/localtime",
    ] {
        if Path::new(etc_item).exists() {
            args.push("--ro-bind".to_string());
            args.push(etc_item.to_string());
            args.push(etc_item.to_string());
        }
    }

    // Extra validated toolchain directories strictly outside real $HOME, real repo,
    // sandbox scratch, and sensitive host prefixes.
    for dir in cfg.extra_ro_dirs {
        let Some(canon) = validate_safe_container_ro_mount(
            dir,
            cfg.real_home,
            cfg.real_repo_root,
            cfg.workspace.root(),
        ) else {
            continue;
        };
        let s = canon.to_string_lossy().into_owned();
        if s.starts_with("/usr")
            || s.starts_with("/bin")
            || s.starts_with("/sbin")
            || s.starts_with("/lib")
        {
            continue;
        }
        args.push("--ro-bind".to_string());
        args.push(s.clone());
        args.push(s);
    }

    args.extend([
        "--dev".to_string(),
        "/dev".to_string(),
        "--proc".to_string(),
        "/proc".to_string(),
        "--tmpfs".to_string(),
        "/tmp".to_string(),
        "--tmpfs".to_string(),
        "/var".to_string(),
        "--dir".to_string(),
        "/var/tmp".to_string(),
        "--tmpfs".to_string(),
        "/run".to_string(),
        "--dir".to_string(),
        "/home".to_string(),
        "--dir".to_string(),
        "/home/pdd".to_string(),
    ]);

    let ws_work = cfg.workspace.work_dir().to_string_lossy().into_owned();
    let ws_home = cfg.workspace.home_dir().to_string_lossy().into_owned();
    let ws_tmp = cfg.workspace.tmp_dir().to_string_lossy().into_owned();
    let ws_rep = cfg.workspace.report_dir().to_string_lossy().into_owned();
    let ws_sock = cfg.workspace.sock_dir().to_string_lossy().into_owned();
    let ws_ep = cfg
        .workspace
        .endpoints_file()
        .to_string_lossy()
        .into_owned();

    args.extend([
        "--bind".to_string(),
        ws_home,
        "/home/pdd".to_string(),
        "--bind".to_string(),
        ws_tmp,
        "/tmp".to_string(),
        "--bind".to_string(),
        ws_work.clone(),
        "/work".to_string(),
        "--bind".to_string(),
        ws_rep,
        "/report".to_string(),
        "--ro-bind".to_string(),
        ws_ep,
        "/pdd/endpoints.json".to_string(),
        "--bind".to_string(),
        ws_sock,
        "/pdd/sock".to_string(),
        "--chdir".to_string(),
        sanitize_bwrap_rel_cwd(rel_cwd),
        "--clearenv".to_string(),
    ]);

    for (k, v) in clean_env {
        args.push("--setenv".to_string());
        args.push(k.clone());
        args.push(v.clone());
    }

    args.push("--".to_string());
    args.push(program.to_string());
    args.extend(program_args.iter().cloned());
    args
}

/// Run a command inside Linux `bwrap`.
pub fn run_in_bwrap(
    cfg: &BwrapConfig<'_>,
    program: &str,
    program_args: &[String],
    clean_env: &BTreeMap<String, String>,
    timeout_ms: u64,
) -> Result<ExecResult, String> {
    run_in_bwrap_with_stdin(
        cfg,
        program,
        program_args,
        clean_env,
        None,
        None,
        timeout_ms,
    )
}

/// Run a command inside Linux `bwrap` with optional stdin and safe relative cwd under `/work`.
pub fn run_in_bwrap_with_stdin(
    cfg: &BwrapConfig<'_>,
    program: &str,
    program_args: &[String],
    clean_env: &BTreeMap<String, String>,
    stdin_bytes: Option<&[u8]>,
    rel_cwd: Option<&str>,
    timeout_ms: u64,
) -> Result<ExecResult, String> {
    let args = build_bwrap_args_with_cwd(cfg, program, program_args, clean_env, rel_cwd);
    let mut cmd = Command::new(cfg.bwrap_bin);
    cmd.args(&args).env_clear();
    Ok(run_prepared_command(cmd, stdin_bytes, timeout_ms))
}

/// Build the argument vector for the quick `bwrap` startup namespace probe,
/// mirroring the host's `/usr`, `/bin`, `/sbin`, `/lib`, `/lib64`, `/lib32` layout
/// so dynamic linkers such as `/lib64/ld-linux-x86-64.so.2` resolve on x86_64 Linux.
pub fn build_bwrap_probe_args() -> Vec<String> {
    let mut args = vec![
        "--unshare-user".to_string(),
        "--disable-userns".to_string(),
        "--assert-userns-disabled".to_string(),
        "--unshare-net".to_string(),
        "--unshare-pid".to_string(),
        "--die-with-parent".to_string(),
    ];
    for sys in ["/usr", "/bin", "/sbin", "/lib", "/lib64", "/lib32"] {
        push_system_mount(&mut args, sys);
    }
    args.extend([
        "--dev".to_string(),
        "/dev".to_string(),
        "--proc".to_string(),
        "/proc".to_string(),
        "--".to_string(),
        "/bin/true".to_string(),
    ]);
    args
}

/// Quick startup check to determine whether `bwrap` can actually create
/// unprivileged namespaces on this kernel (catches Ubuntu 24.04 AppArmor blocks).
pub fn probe_bwrap_startup(bwrap_bin: &Path) -> Result<(), String> {
    let args = build_bwrap_probe_args();
    let mut cmd = Command::new(bwrap_bin);
    cmd.args(&args).env_clear();
    let res = run_prepared_command(cmd, None, 3000);
    if res.ok() {
        Ok(())
    } else {
        Err(format!(
            "bwrap cannot start isolated namespaces: {}",
            res.stderr().trim()
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn bwrap_probe_args_mirror_system_mounts_including_lib64_when_present() {
        let args = build_bwrap_probe_args();
        assert!(args.contains(&"--unshare-user".to_string()));
        assert!(args.contains(&"--disable-userns".to_string()));
        assert!(args.contains(&"--assert-userns-disabled".to_string()));
        assert!(args.contains(&"--unshare-net".to_string()));
        assert!(args.contains(&"--unshare-pid".to_string()));
        assert!(args.contains(&"--die-with-parent".to_string()));
        assert!(args.contains(&"/bin/true".to_string()));
        if Path::new("/lib64").symlink_metadata().is_ok() {
            assert!(
                args.contains(&"/lib64".to_string()),
                "probe args must mount /lib64 when present on host: {args:?}"
            );
        }
    }

    #[test]
    fn bwrap_args_filter_sensitive_extra_ro_dirs_and_exclude_secrets() {
        let dir = tempdir().unwrap();
        let repo = dir.path().join("repo");
        let home = dir.path().join("home");
        let tool_parent = tempfile::tempdir_in("/tmp").unwrap();
        let safe_tool = tool_parent.path().join("safe-bwrap-tool");
        fs::create_dir_all(&repo).unwrap();
        fs::create_dir_all(&home).unwrap();
        fs::create_dir_all(&safe_tool).unwrap();
        let ws = DisposableWorkspace::prepare(&repo, "bwp12345").unwrap();
        let cfg = BwrapConfig {
            bwrap_bin: Path::new("/usr/bin/bwrap"),
            workspace: &ws,
            extra_ro_dirs: &[PathBuf::from("/etc/ssh"), home.clone(), safe_tool.clone()],
            real_home: &home,
            real_repo_root: &repo,
        };
        let args = build_bwrap_args(&cfg, "sh", &["-c".into(), "true".into()], &BTreeMap::new());
        assert!(!args.iter().any(|a| a.contains("/etc/shadow")));
        assert!(!args.iter().any(|a| a.contains("/etc/ssh")));
        assert!(!args.iter().any(|a| a == &home.to_string_lossy()));
        assert!(args.iter().any(|a| a.contains("safe-bwrap-tool")));
    }
}
