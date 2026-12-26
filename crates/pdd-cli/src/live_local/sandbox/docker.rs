// Prompt: prompts/cli/live-local-sandbox.prompt.md

//! Real locked-container sandbox fallback (`docker run --network none --read-only
//! --cap-drop ALL --security-opt no-new-privileges`).
//!
//! Used when native Seatbelt (macOS) or `bwrap` (Linux) cannot start, provided
//! a digest-pinned PDD sandbox runner image is available and passes the exact
//! same fail-closed self-test probes.

use super::workspace::DisposableWorkspace;
use pdd_core::live_local::{
    find_docker_runner_image_readonly, is_docker_daemon_ready_readonly,
    is_forbidden_locked_docker_tool_binary, is_locked_docker_builtin_tool, is_valid_tool_binary,
    LOCKED_SANDBOX_RUNNER_REFS,
};
use pdd_infra::fs_safe::current_uid;
use pdd_infra::subprocess::{run_direct_command, run_prepared_command, ExecResult};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

const EXACT_BLOCKED_SYSTEM_PATHS: &[&str] = &[
    "/",
    "/bin",
    "/sbin",
    "/usr",
    "/usr/bin",
    "/usr/sbin",
    "/usr/local",
    "/usr/local/bin",
    "/lib",
    "/lib64",
    "/tmp",
    "/private/tmp",
];

const SENSITIVE_PREFIX_PATHS: &[&str] = &[
    "/etc",
    "/var",
    "/proc",
    "/sys",
    "/dev",
    "/private/etc",
    "/private/var",
    "/run",
    "/root",
    "/home",
    "/work",
    "/report",
    "/pdd",
];

const SENSITIVE_TMP_PREFIXES: &[&str] = &["tmux-", "herdr-", "ssh-", "systemd-", "pdd-hc-"];

/// Configuration for running a sandboxed command in a locked Docker container.
#[derive(Debug, Clone)]
pub struct LockedDockerConfig<'a> {
    pub docker_bin: &'a Path,
    pub runner_image_ref: &'a str,
    pub run_id: &'a str,
    pub workspace: &'a DisposableWorkspace,
    pub real_home: &'a Path,
    pub real_repo_root: &'a Path,
    pub extra_ro_dirs: &'a [PathBuf],
    pub extra_ro_tool_files: &'a [(String, PathBuf)],
}

fn is_pdd_scratch_dir_name(name: &str) -> bool {
    let Some(suffix) = name.strip_prefix("pdd-") else {
        return false;
    };
    (suffix.len() >= 8 && suffix.chars().all(|c| c.is_ascii_hexdigit()))
        || suffix.starts_with("orp")
        || suffix.starts_with("liv")
}

/// Canonicalize and strictly validate an optional read-only mount path for `LockedDocker`.
///
/// Rejects:
/// - non-absolute or non-existent paths
/// - any path containing `,`, `\n`, `\r`, or `\0` (prevents Docker `--mount` CSV injection!)
/// - paths inside `real_home`, `real_repo_root`, or `sandbox_root`
/// - paths equal to OR beneath sensitive OS/container prefixes (`/etc`, `/var`, `/proc`, `/sys`,
///   `/dev`, `/private/etc`, `/private/var`, `/run`, `/root`, `/home`, `/work`, `/report`, `/pdd`)
/// - exact root/system/tmp directories (`/`, `/bin`, `/usr/bin`, `/tmp`, ...)
/// - sensitive `/tmp` prefixes (`/tmp/tmux-*`, `/tmp/herdr-*`, `/tmp/ssh-*`, `/tmp/systemd-*`,
///   `/tmp/pdd-hc-*`, or another PDD sandbox scratch dir `/tmp/pdd-<hex>`).
pub fn validate_safe_container_ro_mount(
    path: &Path,
    real_home: &Path,
    real_repo_root: &Path,
    sandbox_root: &Path,
) -> Option<PathBuf> {
    if !path.is_absolute() {
        return None;
    }
    let canon = std::fs::canonicalize(path).ok()?;
    if !canon.is_dir() && !canon.is_file() {
        return None;
    }
    let canon_str = canon.to_str()?;
    if canon_str.contains(',')
        || canon_str.contains('\n')
        || canon_str.contains('\r')
        || canon_str.contains('\0')
    {
        return None;
    }
    let canon_home = std::fs::canonicalize(real_home).unwrap_or_else(|_| real_home.to_path_buf());
    let canon_repo =
        std::fs::canonicalize(real_repo_root).unwrap_or_else(|_| real_repo_root.to_path_buf());
    let canon_sb =
        std::fs::canonicalize(sandbox_root).unwrap_or_else(|_| sandbox_root.to_path_buf());
    if canon.starts_with(&canon_home)
        || canon.starts_with(&canon_repo)
        || canon.starts_with(&canon_sb)
    {
        return None;
    }
    for exact in EXACT_BLOCKED_SYSTEM_PATHS {
        if canon == Path::new(exact) {
            return None;
        }
    }
    for prefix in SENSITIVE_PREFIX_PATHS {
        if canon.starts_with(Path::new(prefix)) {
            return None;
        }
    }
    // Check sensitive `/tmp/<name>` and `/private/tmp/<name>` subdirectories.
    for tmp_base in [Path::new("/tmp"), Path::new("/private/tmp")] {
        if let Ok(rel) = canon.strip_prefix(tmp_base) {
            if let Some(first) = rel.components().next() {
                let name = first.as_os_str().to_string_lossy();
                if SENSITIVE_TMP_PREFIXES.iter().any(|p| name.starts_with(p))
                    || is_pdd_scratch_dir_name(&name)
                {
                    return None;
                }
            }
        }
    }
    Some(canon)
}

/// Validate a single host executable file for read-only bind mounting at `/pdd-tools/<binary>`
/// inside `LockedDocker`. Never mounts directories, sensitive OS trees, home/repo/sandbox paths,
/// or privileged/escape binaries (`docker`, `sudo`, `ssh`, `gpg`, etc.).
pub fn validate_safe_container_ro_tool_file(
    binary: &str,
    path: &Path,
    real_home: &Path,
    real_repo_root: &Path,
    sandbox_root: &Path,
) -> Option<PathBuf> {
    if !is_valid_tool_binary(binary) || is_forbidden_locked_docker_tool_binary(binary) {
        return None;
    }
    if !path.is_absolute() {
        return None;
    }
    let canon = std::fs::canonicalize(path).ok()?;
    if !canon.is_file() {
        return None;
    }
    let canon_str = canon.to_str()?;
    if canon_str.contains(',')
        || canon_str.contains('\n')
        || canon_str.contains('\r')
        || canon_str.contains('\0')
    {
        return None;
    }
    let canon_home = std::fs::canonicalize(real_home).unwrap_or_else(|_| real_home.to_path_buf());
    let canon_repo =
        std::fs::canonicalize(real_repo_root).unwrap_or_else(|_| real_repo_root.to_path_buf());
    let canon_sb =
        std::fs::canonicalize(sandbox_root).unwrap_or_else(|_| sandbox_root.to_path_buf());
    if canon.starts_with(&canon_home)
        || canon.starts_with(&canon_repo)
        || canon.starts_with(&canon_sb)
    {
        return None;
    }
    for prefix in SENSITIVE_PREFIX_PATHS {
        if canon.starts_with(Path::new(prefix)) {
            return None;
        }
    }
    for tmp_base in [Path::new("/tmp"), Path::new("/private/tmp")] {
        if let Ok(rel) = canon.strip_prefix(tmp_base) {
            if let Some(first) = rel.components().next() {
                let name = first.as_os_str().to_string_lossy();
                if SENSITIVE_TMP_PREFIXES.iter().any(|p| name.starts_with(p))
                    || is_pdd_scratch_dir_name(&name)
                {
                    return None;
                }
            }
        }
    }
    Some(canon)
}

fn sanitize_container_rel_cwd(rel_cwd: Option<&str>) -> String {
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

/// Build the locked `docker run` argument vector.
pub fn build_locked_docker_args(
    cfg: &LockedDockerConfig<'_>,
    program: &str,
    program_args: &[String],
    clean_env: &BTreeMap<String, String>,
) -> Vec<String> {
    build_locked_docker_args_with_cwd(cfg, program, program_args, clean_env, None)
}

/// Build the locked `docker run` argument vector with optional safe relative `cwd` under `/work`.
pub fn build_locked_docker_args_with_cwd(
    cfg: &LockedDockerConfig<'_>,
    program: &str,
    program_args: &[String],
    clean_env: &BTreeMap<String, String>,
    rel_cwd: Option<&str>,
) -> Vec<String> {
    let ws_work = cfg.workspace.work_dir().to_string_lossy().into_owned();
    let ws_rep = cfg.workspace.report_dir().to_string_lossy().into_owned();
    let ws_ep = cfg
        .workspace
        .endpoints_file()
        .to_string_lossy()
        .into_owned();
    let ws_sock = cfg.workspace.sock_dir().to_string_lossy().into_owned();
    let uid = current_uid();
    let user_spec = format!("{uid}:{uid}");

    let mut args = vec![
        "run".to_string(),
        "--rm".to_string(),
        "--init".to_string(),
        "--network".to_string(),
        "none".to_string(),
        "--read-only".to_string(),
        "--cap-drop".to_string(),
        "ALL".to_string(),
        "--security-opt".to_string(),
        "no-new-privileges".to_string(),
        "--pids-limit".to_string(),
        "128".to_string(),
        "--memory".to_string(),
        "512m".to_string(),
        "--user".to_string(),
        user_spec,
        "--label".to_string(),
        "pdd.managed=true".to_string(),
        "--label".to_string(),
        format!("pdd.run_id={}", cfg.run_id),
        "--label".to_string(),
        "pdd.role=sandbox".to_string(),
        "--tmpfs".to_string(),
        "/tmp:rw,nosuid,nodev,size=128m".to_string(),
        "--tmpfs".to_string(),
        "/home/pdd:rw,nosuid,nodev,size=64m".to_string(),
        "--mount".to_string(),
        format!("type=bind,src={ws_work},dst=/work"),
        "--mount".to_string(),
        format!("type=bind,src={ws_rep},dst=/report"),
        "--mount".to_string(),
        format!("type=bind,src={ws_ep},dst=/pdd/endpoints.json,readonly"),
        "--mount".to_string(),
        format!("type=bind,src={ws_sock},dst=/pdd/sock"),
        "--workdir".to_string(),
        sanitize_container_rel_cwd(rel_cwd),
    ];

    let mut path_prefixes: Vec<String> = Vec::new();
    let mut mounted_tools = std::collections::BTreeSet::new();
    for (binary, path) in cfg.extra_ro_tool_files {
        if is_locked_docker_builtin_tool(binary, Some(cfg.runner_image_ref)) {
            continue;
        }
        if !mounted_tools.insert(binary.clone()) {
            continue;
        }
        if let Some(canon) = validate_safe_container_ro_tool_file(
            binary,
            path,
            cfg.real_home,
            cfg.real_repo_root,
            cfg.workspace.root(),
        ) {
            let src = canon.to_string_lossy();
            args.push("--mount".to_string());
            args.push(format!(
                "type=bind,src={src},dst=/pdd-tools/{binary},readonly"
            ));
            if !path_prefixes.iter().any(|p| p == "/pdd-tools") {
                path_prefixes.push("/pdd-tools".to_string());
            }
        }
    }

    for dir in cfg.extra_ro_dirs {
        if let Some(canon) = validate_safe_container_ro_mount(
            dir,
            cfg.real_home,
            cfg.real_repo_root,
            cfg.workspace.root(),
        ) {
            let d = canon.to_string_lossy().into_owned();
            args.push("--mount".to_string());
            args.push(format!("type=bind,src={d},dst={d},readonly"));
            if !path_prefixes.contains(&d) {
                path_prefixes.push(d);
            }
        }
    }

    if !path_prefixes.is_empty() {
        let joined = format!("/usr/local/bin:/usr/bin:/bin:{}", path_prefixes.join(":"));
        args.push("-e".to_string());
        args.push(format!("PATH={joined}"));
    }

    for (k, v) in clean_env {
        // Never overwrite container's built-in PATH with host paths that don't exist in container.
        if k == "PATH" {
            continue;
        }
        args.push("-e".to_string());
        args.push(format!("{k}={v}"));
    }

    args.push(cfg.runner_image_ref.to_string());
    args.push(program.to_string());
    args.extend(program_args.iter().cloned());
    args
}

/// Ensure one of PDD's built-in digest-pinned fallback runner images is present locally.
///
/// Checks local Docker cache first (zero network). When the Docker daemon is reachable
/// but no pinned runner image is cached yet (e.g., fresh Ubuntu 24.04 machines where
/// AppArmor restricts `bwrap`), pulls ONLY PDD's hardcoded primary digest-pinned runner
/// image (`LOCKED_SANDBOX_RUNNER_REFS[0]`) and verifies `docker image inspect` before
/// returning. Fails closed (`None`) if Docker is unreachable, offline, or pull fails.
pub fn ensure_locked_docker_runner_image(
    docker_bin: &Path,
    repo_root: &Path,
    env: &BTreeMap<String, String>,
) -> Option<String> {
    if let Some(cached) = find_docker_runner_image_readonly(repo_root, env, 3_000) {
        return Some(cached);
    }
    if !is_docker_daemon_ready_readonly(repo_root, env, 3_000) {
        return None;
    }
    let primary = *LOCKED_SANDBOX_RUNNER_REFS.first()?;
    if !primary.contains("@sha256:") {
        return None;
    }
    let docker_str = docker_bin.to_string_lossy();
    let pull = run_direct_command(
        &docker_str,
        &[
            "pull".to_string(),
            "--quiet".to_string(),
            primary.to_string(),
        ],
        Path::new("/"),
        env,
        120_000,
    );
    if !pull.ok() {
        return None;
    }
    let inspect = run_direct_command(
        &docker_str,
        &[
            "image".to_string(),
            "inspect".to_string(),
            primary.to_string(),
        ],
        Path::new("/"),
        env,
        3_000,
    );
    if inspect.ok() {
        Some(primary.to_string())
    } else {
        None
    }
}

/// Execute a command inside the locked Docker container fallback.
pub fn run_in_locked_docker(
    cfg: &LockedDockerConfig<'_>,
    program: &str,
    program_args: &[String],
    clean_env: &BTreeMap<String, String>,
    timeout_ms: u64,
) -> Result<ExecResult, String> {
    run_in_locked_docker_with_stdin(
        cfg,
        program,
        program_args,
        clean_env,
        None,
        None,
        timeout_ms,
    )
}

/// Execute a command inside the locked Docker container fallback with optional stdin and relative cwd.
static LOCKED_DOCKER_CONTAINER_SEQ: AtomicU64 = AtomicU64::new(1);

fn locked_docker_container_name(run_id: &str) -> String {
    let safe_run: String = run_id
        .chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .take(16)
        .collect();
    let safe_run = if safe_run.is_empty() {
        "run".to_string()
    } else {
        safe_run
    };
    let seq = LOCKED_DOCKER_CONTAINER_SEQ.fetch_add(1, Ordering::Relaxed);
    format!("pdd-sbx-{safe_run}-{}-{seq}", std::process::id())
}

pub fn run_in_locked_docker_with_stdin(
    cfg: &LockedDockerConfig<'_>,
    program: &str,
    program_args: &[String],
    clean_env: &BTreeMap<String, String>,
    stdin_bytes: Option<&[u8]>,
    rel_cwd: Option<&str>,
    timeout_ms: u64,
) -> Result<ExecResult, String> {
    let cname = locked_docker_container_name(cfg.run_id);
    let mut args =
        build_locked_docker_args_with_cwd(cfg, program, program_args, clean_env, rel_cwd);
    args.insert(1, cname.clone());
    args.insert(1, "--name".to_string());
    if stdin_bytes.is_some() {
        args.insert(1, "-i".to_string());
    }
    let mut cmd = Command::new(cfg.docker_bin);
    cmd.args(&args);
    let res = run_prepared_command(cmd, stdin_bytes, timeout_ms);
    if res.timed_out() {
        // If `docker run` was killed by timeout while dockerd was still creating or starting
        // the container, `--rm` may not fire; force-remove by deterministic name.
        let mut rm = Command::new(cfg.docker_bin);
        rm.args(["rm", "-f", &cname]);
        let _ = run_prepared_command(rm, None, 10_000);
    }
    Ok(res)
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn locked_docker_args_enforce_network_none_readonly_drop_caps_and_filter_ro_mounts() {
        let dir = tempdir().unwrap();
        let tool_parent = tempfile::tempdir_in("/tmp").unwrap();
        let repo = dir.path().join("repo");
        let home = dir.path().join("home");
        let csv_evil = tool_parent.path().join("bin,readonly=0");
        let safe_tool = tool_parent.path().join("safe-tool-bin");
        std::fs::create_dir_all(&repo).unwrap();
        std::fs::create_dir_all(&home).unwrap();
        std::fs::create_dir_all(&csv_evil).unwrap();
        std::fs::create_dir_all(&safe_tool).unwrap();
        let ws = DisposableWorkspace::prepare(&repo, "dck12345").unwrap();

        // CSV injection & sensitive prefixes MUST be rejected!
        assert!(validate_safe_container_ro_mount(&csv_evil, &home, &repo, ws.root()).is_none());
        assert!(
            validate_safe_container_ro_mount(Path::new("/etc"), &home, &repo, ws.root()).is_none()
        );
        assert!(
            validate_safe_container_ro_mount(Path::new("/etc/ssh"), &home, &repo, ws.root())
                .is_none()
        );
        assert!(validate_safe_container_ro_mount(ws.root(), &home, &repo, ws.root()).is_none());
        assert!(validate_safe_container_ro_mount(&safe_tool, &home, &repo, ws.root()).is_some());

        let cfg = LockedDockerConfig {
            docker_bin: Path::new("/usr/bin/docker"),
            runner_image_ref:
                "python@sha256:5b5fe805d367f8f5a359ded6ab2652b7f9a206453ee6ee789c0045ba6ec15016",
            run_id: "dck12345",
            workspace: &ws,
            real_home: &home,
            real_repo_root: &repo,
            extra_ro_dirs: &[
                csv_evil.clone(),
                PathBuf::from("/etc/ssh"),
                safe_tool.clone(),
            ],
            extra_ro_tool_files: &[],
        };
        let args =
            build_locked_docker_args(&cfg, "sh", &["-c".into(), "true".into()], &BTreeMap::new());
        assert!(args.windows(2).any(|w| w == ["--network", "none"]));
        assert!(args.contains(&"--read-only".to_string()));
        assert!(args.windows(2).any(|w| w == ["--cap-drop", "ALL"]));
        assert!(args
            .windows(2)
            .any(|w| w == ["--security-opt", "no-new-privileges"]));
        assert!(!args.iter().any(|a| a.contains("readonly=0")));
        assert!(!args.iter().any(|a| a.contains("/etc/ssh")));
        assert!(args.iter().any(|a| a.contains("safe-tool-bin")));
    }

    #[test]
    fn ensure_locked_docker_runner_image_fails_closed_when_daemon_unreachable() {
        let dir = tempdir().unwrap();
        let mut env = BTreeMap::new();
        if let Ok(path) = std::env::var("PATH") {
            env.insert("PATH".to_string(), path);
        }
        env.insert(
            "DOCKER_HOST".to_string(),
            "unix:///nonexistent/pdd-unreachable-docker.sock".to_string(),
        );
        assert!(ensure_locked_docker_runner_image(Path::new("docker"), dir.path(), &env).is_none());
    }
}
