// Prompt: prompts/cli/code-space-jit-promote.prompt.md

//! Workspace-scoped file-read isolation for the Code-Space JIT builder.
//!
//! Restricts the builder process to reading only the throwaway `live-copy`,
//! system libraries, the builder's own runtime/sign-in directory (e.g., Node,
//! Codex installation, and `CODEX_HOME`), and a private scratch temp dir,
//! blocking sibling host project directories and unrelated `$HOME` folders
//! while keeping Node, sign-in, and direct network access intact.
//!
//! Backends:
//! - Linux: kernel Landlock (`pre_exec`, ABI v1+, no userns required), with
//!   Bubblewrap (`bwrap`, without `--unshare-net`) fallback when Landlock is
//!   unavailable.
//! - macOS: Seatbelt (`/usr/bin/sandbox-exec -p <profile>`).

use std::{
    collections::BTreeSet,
    env, fs, io,
    path::{Path, PathBuf},
    process::Command,
};

#[derive(Debug, Clone)]
pub struct BuilderReadLimit {
    pub copy_dir: PathBuf,
    pub scratch_tmp: PathBuf,
    pub extra_ro_paths: Vec<PathBuf>,
    pub extra_rw_paths: Vec<PathBuf>,
    pub real_home: Option<PathBuf>,
    pub real_repo_root: Option<PathBuf>,
}

fn canonical_or_self(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

fn is_forbidden_prefix(
    candidate: &Path,
    real_home: Option<&Path>,
    real_repo_root: Option<&Path>,
) -> bool {
    let canon = canonical_or_self(candidate);
    for raw in [candidate, canon.as_path()] {
        if matches!(
            raw.to_str(),
            Some(
                "/" | "/home"
                    | "/Users"
                    | "/tmp"
                    | "/private/tmp"
                    | "/var"
                    | "/var/tmp"
                    | "/private/var/tmp"
            )
        ) {
            return true;
        }
        if let Some(home) = real_home {
            let home_c = canonical_or_self(home);
            for h in [home, home_c.as_path()] {
                if h.starts_with(raw) {
                    return true;
                }
                for sensitive in [
                    ".local",
                    ".local/share",
                    ".local/state",
                    ".config",
                    ".cache",
                    ".cargo",
                    ".npm",
                    ".ssh",
                    ".aws",
                    ".gnupg",
                ] {
                    let s = h.join(sensitive);
                    if raw == s {
                        return true;
                    }
                    if matches!(
                        sensitive,
                        ".local/share" | ".local/state" | ".ssh" | ".aws" | ".gnupg"
                    ) && raw.starts_with(&s)
                    {
                        return true;
                    }
                }
            }
        }
        if let Some(repo) = real_repo_root {
            let repo_c = canonical_or_self(repo);
            for r in [repo, repo_c.as_path()] {
                if r.starts_with(raw) || raw.starts_with(r) {
                    return true;
                }
            }
        }
    }
    false
}

/// If `canon` lives inside a `node_modules` package (e.g.
/// `.../node_modules/@openai/codex/bin/codex.js`), return that package root
/// so only the package is readable rather than a broader prefix.
fn node_modules_package_root(canon: &Path) -> Option<PathBuf> {
    let comps: Vec<_> = canon.components().collect();
    for (idx, comp) in comps.iter().enumerate() {
        if comp.as_os_str() == "node_modules" {
            let next = comps.get(idx + 1)?.as_os_str().to_str()?;
            let pkg_end = if next.starts_with('@') {
                idx + 3
            } else {
                idx + 2
            };
            if pkg_end <= comps.len() {
                let mut root = PathBuf::new();
                for c in &comps[..pkg_end] {
                    root.push(c.as_os_str());
                }
                return Some(root);
            }
        }
    }
    None
}

fn find_in_path(program: &str) -> Option<PathBuf> {
    let direct = Path::new(program);
    if direct.components().count() > 1 {
        return direct.exists().then(|| direct.to_path_buf());
    }
    let path_var = env::var_os("PATH")?;
    for dir in env::split_paths(&path_var) {
        let candidate = dir.join(program);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

fn push_safe_ro(
    set: &mut BTreeSet<PathBuf>,
    path: PathBuf,
    real_home: Option<&Path>,
    real_repo_root: Option<&Path>,
) {
    if !path.exists() {
        return;
    }
    if !is_forbidden_prefix(&path, real_home, real_repo_root) {
        let canon = canonical_or_self(&path);
        set.insert(path);
        if !is_forbidden_prefix(&canon, real_home, real_repo_root) {
            set.insert(canon);
        }
    }
}

fn add_runtime_prefix(
    set: &mut BTreeSet<PathBuf>,
    bin: &Path,
    allow_prefix_dir: bool,
    real_home: Option<&Path>,
    real_repo_root: Option<&Path>,
) {
    if !bin.exists() {
        return;
    }
    let canon = canonical_or_self(bin);
    push_safe_ro(set, bin.to_path_buf(), real_home, real_repo_root);
    push_safe_ro(set, canon.clone(), real_home, real_repo_root);
    if !allow_prefix_dir {
        return;
    }
    if let Some(pkg_root) = node_modules_package_root(&canon) {
        push_safe_ro(set, pkg_root, real_home, real_repo_root);
        return;
    }
    if let Some(parent) = canon.parent() {
        if parent.file_name().and_then(|s| s.to_str()) == Some("bin") {
            let grandparent = parent.parent().unwrap_or(parent);
            if !is_forbidden_prefix(grandparent, real_home, real_repo_root) {
                push_safe_ro(set, grandparent.to_path_buf(), real_home, real_repo_root);
                return;
            }
        }
        if !is_forbidden_prefix(parent, real_home, real_repo_root) {
            push_safe_ro(set, parent.to_path_buf(), real_home, real_repo_root);
        }
    }
}

/// Resolve the minimal read-only runtime paths and read-write auth/state paths
/// needed by the builder without exposing `$HOME` or sibling project folders.
pub fn resolve_builder_read_limit(
    copy_dir: &Path,
    scratch_tmp: &Path,
    builder_bin: Option<&Path>,
    real_home: Option<&Path>,
    real_repo_root: Option<&Path>,
) -> BuilderReadLimit {
    let mut ro = BTreeSet::new();
    let mut rw = BTreeSet::new();

    if let Some(bin) = builder_bin {
        // Custom builder binary/script: allow the executable itself (not its parent dir)
        // plus standard script interpreter runtime prefixes (node/python3) if installed outside /usr.
        add_runtime_prefix(&mut ro, bin, false, real_home, real_repo_root);
        for tool in ["node", "python3", "python"] {
            if let Some(found) = find_in_path(tool) {
                add_runtime_prefix(&mut ro, &found, true, real_home, real_repo_root);
            }
        }
    } else {
        // Built-in Codex builder: allow Codex install prefix, Node runtime prefix,
        // and Codex sign-in/session directory (CODEX_HOME or $HOME/.codex).
        for tool in ["codex", "node"] {
            if let Some(found) = find_in_path(tool) {
                add_runtime_prefix(&mut ro, &found, true, real_home, real_repo_root);
            }
        }
        let codex_home = env::var_os("CODEX_HOME")
            .map(PathBuf::from)
            .filter(|p| !p.as_os_str().is_empty())
            .or_else(|| real_home.map(|h| h.join(".codex")));
        if let Some(dir) = codex_home {
            if dir.exists() && !is_forbidden_prefix(&dir, real_home, real_repo_root) {
                let canon = canonical_or_self(&dir);
                rw.insert(dir);
                if !is_forbidden_prefix(&canon, real_home, real_repo_root) {
                    rw.insert(canon);
                }
            }
        }
        if let Some(home) = real_home {
            let cfg = home.join(".config/codex");
            if cfg.exists() && !is_forbidden_prefix(&cfg, real_home, real_repo_root) {
                let canon = canonical_or_self(&cfg);
                rw.insert(cfg);
                if !is_forbidden_prefix(&canon, real_home, real_repo_root) {
                    rw.insert(canon);
                }
            }
        }
    }

    BuilderReadLimit {
        copy_dir: canonical_or_self(copy_dir),
        scratch_tmp: canonical_or_self(scratch_tmp),
        extra_ro_paths: ro.into_iter().collect(),
        extra_rw_paths: rw.into_iter().collect(),
        real_home: real_home.map(Path::to_path_buf),
        real_repo_root: real_repo_root.map(Path::to_path_buf),
    }
}

#[cfg(target_os = "linux")]
const LINUX_SYSTEM_RO_DIRS: &[&str] = &[
    "/usr",
    "/bin",
    "/sbin",
    "/lib",
    "/lib64",
    "/lib32",
    "/proc/cpuinfo",
    "/proc/meminfo",
    "/proc/stat",
    "/proc/version",
    "/proc/uptime",
    "/proc/sys/vm/overcommit_memory",
    "/sys/devices/system/cpu",
];

const LINUX_SYSTEM_ETC_RO: &[&str] = &[
    "/etc/alternatives",
    "/etc/ssl",
    "/etc/ca-certificates",
    "/etc/ld.so.cache",
    "/etc/ld.so.conf",
    "/etc/ld.so.conf.d",
    "/etc/resolv.conf",
    "/etc/hosts",
    "/etc/nsswitch.conf",
    "/etc/passwd",
    "/etc/group",
    "/etc/localtime",
    "/etc/gai.conf",
    "/etc/protocols",
    "/etc/services",
    "/etc/gitconfig",
];

#[cfg(target_os = "linux")]
const LINUX_SYSTEM_RW_DEVS: &[&str] = &[
    "/dev/null",
    "/dev/zero",
    "/dev/random",
    "/dev/urandom",
    "/dev/tty",
    "/dev/pts",
];

fn sbpl_escape(path: &Path) -> String {
    path.to_string_lossy()
        .replace('\\', "\\\\")
        .replace('"', "\\\"")
}

/// Render the macOS Seatbelt profile that limits builder file reads strictly to
/// the throwaway workspace copy, system runtimes, and Codex sign-in while
/// preserving Node, sign-in, and direct network access.
pub fn render_builder_seatbelt_profile(limit: &BuilderReadLimit) -> String {
    let mut sb = String::new();
    sb.push_str("(version 1)\n");
    sb.push_str("(deny default)\n");
    sb.push_str("(allow process-fork)\n");
    sb.push_str("(allow process-exec)\n");
    sb.push_str("(allow file-map-executable)\n");
    sb.push_str("(allow process-info* (target same-sandbox))\n");
    sb.push_str("(allow signal (target same-sandbox))\n");
    sb.push_str("(allow sysctl-read)\n");
    sb.push_str("(allow mach-lookup)\n");
    sb.push_str("(allow network*)\n");
    sb.push_str("(allow file-read-metadata)\n");
    sb.push_str("(allow file-ioctl (literal \"/dev/null\") (literal \"/dev/tty\"))\n");

    // Read-only system runtimes, workspace copy, and resolved tool prefixes.
    sb.push_str("(allow file-read*\n");
    sb.push_str("  (literal \"/\")\n");
    for sys_dir in [
        "/System",
        "/usr",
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
    sb.push_str(&format!(
        "  (subpath \"{}\")\n",
        sbpl_escape(&limit.copy_dir)
    ));
    for path in &limit.extra_ro_paths {
        if path.is_dir() {
            sb.push_str(&format!("  (subpath \"{}\")\n", sbpl_escape(path)));
        } else {
            sb.push_str(&format!("  (literal \"{}\")\n", sbpl_escape(path)));
        }
    }
    sb.push_str(")\n");

    // Read-write strictly inside private scratch tmp, Codex auth/state dir, and standard /dev nodes.
    sb.push_str("(allow file-read* file-write*\n");
    sb.push_str(&format!(
        "  (subpath \"{}\")\n",
        sbpl_escape(&limit.scratch_tmp)
    ));
    for path in &limit.extra_rw_paths {
        if path.is_dir() {
            sb.push_str(&format!("  (subpath \"{}\")\n", sbpl_escape(path)));
        } else {
            sb.push_str(&format!("  (literal \"{}\")\n", sbpl_escape(path)));
        }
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
    sb
}

/// Build Linux Bubblewrap (`bwrap`) fallback arguments that hide sibling project
/// folders and unrelated `$HOME` paths while preserving Node, sign-in, and direct
/// network access (no `--unshare-net`).
pub fn build_bwrap_read_limit_args(
    limit: &BuilderReadLimit,
    program: &str,
    program_args: &[String],
) -> Vec<String> {
    let mut args = vec![
        "--unshare-user".to_string(),
        "--unshare-pid".to_string(),
        "--die-with-parent".to_string(),
        "--new-session".to_string(),
    ];
    for sys in ["/usr", "/bin", "/sbin", "/lib", "/lib64", "/lib32"] {
        let p = Path::new(sys);
        if let Ok(meta) = fs::symlink_metadata(p) {
            if meta.file_type().is_symlink() {
                if let Ok(target) = fs::read_link(p) {
                    args.extend([
                        "--symlink".to_string(),
                        target.to_string_lossy().into_owned(),
                        sys.to_string(),
                    ]);
                }
            } else if meta.is_dir() {
                args.extend(["--ro-bind".to_string(), sys.to_string(), sys.to_string()]);
            }
        }
    }
    args.extend(["--dir".to_string(), "/etc".to_string()]);
    for etc in LINUX_SYSTEM_ETC_RO {
        if Path::new(etc).exists() {
            args.extend(["--ro-bind".to_string(), etc.to_string(), etc.to_string()]);
        }
    }
    args.extend([
        "--dev".to_string(),
        "/dev".to_string(),
        "--proc".to_string(),
        "/proc".to_string(),
        "--tmpfs".to_string(),
        "/tmp".to_string(),
        "--tmpfs".to_string(),
        "/home".to_string(),
        "--ro-bind".to_string(),
        limit.copy_dir.to_string_lossy().into_owned(),
        limit.copy_dir.to_string_lossy().into_owned(),
        "--bind".to_string(),
        limit.scratch_tmp.to_string_lossy().into_owned(),
        limit.scratch_tmp.to_string_lossy().into_owned(),
    ]);
    for path in &limit.extra_ro_paths {
        if path.exists() {
            let s = path.to_string_lossy().into_owned();
            args.extend(["--ro-bind".to_string(), s.clone(), s]);
        }
    }
    for path in &limit.extra_rw_paths {
        if path.exists() {
            let s = path.to_string_lossy().into_owned();
            args.extend(["--bind".to_string(), s.clone(), s]);
        }
    }
    args.extend([
        "--chdir".to_string(),
        limit.copy_dir.to_string_lossy().into_owned(),
        "--".to_string(),
        program.to_string(),
    ]);
    args.extend(program_args.iter().cloned());
    args
}

#[cfg(target_os = "linux")]
mod linux_landlock {
    use super::*;
    use std::ffi::CString;
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::process::CommandExt;

    const SYS_LANDLOCK_CREATE_RULESET: libc::c_long = 444;
    const SYS_LANDLOCK_ADD_RULE: libc::c_long = 445;
    const SYS_LANDLOCK_RESTRICT_SELF: libc::c_long = 446;

    const LANDLOCK_CREATE_RULESET_VERSION: u32 = 1;
    const LANDLOCK_RULE_PATH_BENEATH: u32 = 1;

    const FS_EXECUTE: u64 = 1 << 0;
    const FS_WRITE_FILE: u64 = 1 << 1;
    const FS_READ_FILE: u64 = 1 << 2;
    const FS_READ_DIR: u64 = 1 << 3;
    const FS_V1_ALL: u64 = (1 << 13) - 1;
    const FS_REFER: u64 = 1 << 13;
    const FS_TRUNCATE: u64 = 1 << 14;

    #[repr(C)]
    struct LandlockRulesetAttr {
        handled_access_fs: u64,
    }

    #[repr(C, packed)]
    pub(super) struct LandlockPathBeneathAttr {
        allowed_access: u64,
        parent_fd: i32,
    }

    pub(super) fn probe_abi() -> Option<u32> {
        let rc = unsafe {
            libc::syscall(
                SYS_LANDLOCK_CREATE_RULESET,
                std::ptr::null::<libc::c_void>(),
                0usize,
                LANDLOCK_CREATE_RULESET_VERSION as libc::c_ulong,
            )
        };
        if rc >= 1 {
            Some(rc as u32)
        } else {
            None
        }
    }

    struct RuleEntry {
        path: CString,
        is_dir: bool,
        writable: bool,
    }

    fn collect_rules(limit: &BuilderReadLimit) -> io::Result<Vec<RuleEntry>> {
        let mut seen = BTreeSet::new();
        let mut entries = Vec::new();
        let mut push = |path: &Path, writable: bool| {
            let Ok(meta) = fs::metadata(path) else {
                return;
            };
            let canon = canonical_or_self(path);
            let key = (canon.clone(), writable);
            if !seen.insert(key) {
                return;
            }
            if let Ok(cstr) = CString::new(canon.as_os_str().as_bytes()) {
                entries.push(RuleEntry {
                    path: cstr,
                    is_dir: meta.is_dir(),
                    writable,
                });
            }
        };
        for p in LINUX_SYSTEM_RO_DIRS {
            push(Path::new(p), false);
        }
        for p in LINUX_SYSTEM_ETC_RO {
            push(Path::new(p), false);
        }
        for p in LINUX_SYSTEM_RW_DEVS {
            push(Path::new(p), true);
        }
        push(&limit.copy_dir, false);
        push(&limit.scratch_tmp, true);
        for p in &limit.extra_ro_paths {
            push(p, false);
        }
        for p in &limit.extra_rw_paths {
            push(p, true);
        }
        Ok(entries)
    }

    pub(super) fn apply(cmd: &mut Command, limit: &BuilderReadLimit, abi: u32) -> io::Result<()> {
        let rules = collect_rules(limit)?;
        let mut handled_fs = FS_V1_ALL;
        if abi >= 2 {
            handled_fs |= FS_REFER;
        }
        if abi >= 3 {
            handled_fs |= FS_TRUNCATE;
        }
        let ro_dir = FS_EXECUTE | FS_READ_FILE | FS_READ_DIR;
        let ro_file = FS_EXECUTE | FS_READ_FILE;
        let rw_dir = handled_fs;
        let rw_file =
            FS_EXECUTE | FS_READ_FILE | FS_WRITE_FILE | if abi >= 3 { FS_TRUNCATE } else { 0 };

        // SAFETY: closure uses only async-signal-safe syscalls on pre-allocated buffers.
        unsafe {
            cmd.pre_exec(move || {
                if libc::prctl(libc::PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0 {
                    return Err(io::Error::last_os_error());
                }
                let attr = LandlockRulesetAttr {
                    handled_access_fs: handled_fs,
                };
                let rfd = libc::syscall(
                    SYS_LANDLOCK_CREATE_RULESET,
                    &attr as *const LandlockRulesetAttr,
                    std::mem::size_of::<LandlockRulesetAttr>(),
                    0 as libc::c_ulong,
                );
                if rfd < 0 {
                    return Err(io::Error::last_os_error());
                }
                let rfd = rfd as i32;
                for rule in &rules {
                    let fd = libc::open(rule.path.as_ptr(), libc::O_PATH | libc::O_CLOEXEC);
                    if fd < 0 {
                        continue;
                    }
                    let allowed_access = match (rule.is_dir, rule.writable) {
                        (true, true) => rw_dir,
                        (true, false) => ro_dir,
                        (false, true) => rw_file,
                        (false, false) => ro_file,
                    };
                    let beneath = LandlockPathBeneathAttr {
                        allowed_access,
                        parent_fd: fd,
                    };
                    let rc = libc::syscall(
                        SYS_LANDLOCK_ADD_RULE,
                        rfd as libc::c_long,
                        LANDLOCK_RULE_PATH_BENEATH as libc::c_ulong,
                        &beneath as *const LandlockPathBeneathAttr,
                        0 as libc::c_ulong,
                    );
                    libc::close(fd);
                    if rc != 0 {
                        let err = io::Error::last_os_error();
                        libc::close(rfd);
                        return Err(err);
                    }
                }
                // Grant read access to the child process's own `/proc/self` (never `/proc` wholesale)
                // after fork() so other same-UID processes' environ/cmdline remain blocked.
                let proc_self = c"/proc/self";
                let self_fd = libc::open(proc_self.as_ptr(), libc::O_PATH | libc::O_CLOEXEC);
                if self_fd >= 0 {
                    let beneath = LandlockPathBeneathAttr {
                        allowed_access: ro_dir,
                        parent_fd: self_fd,
                    };
                    let rc = libc::syscall(
                        SYS_LANDLOCK_ADD_RULE,
                        rfd as libc::c_long,
                        LANDLOCK_RULE_PATH_BENEATH as libc::c_ulong,
                        &beneath as *const LandlockPathBeneathAttr,
                        0 as libc::c_ulong,
                    );
                    libc::close(self_fd);
                    if rc != 0 {
                        let err = io::Error::last_os_error();
                        libc::close(rfd);
                        return Err(err);
                    }
                }
                let rc = libc::syscall(
                    SYS_LANDLOCK_RESTRICT_SELF,
                    rfd as libc::c_long,
                    0 as libc::c_ulong,
                );
                libc::close(rfd);
                if rc != 0 {
                    return Err(io::Error::last_os_error());
                }
                Ok(())
            });
        }
        Ok(())
    }
}

/// Prepare a builder `Command` with workspace-scoped file-read isolation.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub fn prepare_builder_command(
    program: &str,
    program_args: &[String],
    limit: &BuilderReadLimit,
) -> io::Result<Command> {
    let mut cmd: Command = {
        #[cfg(target_os = "linux")]
        {
            if let Some(abi) = linux_landlock::probe_abi() {
                let mut c = Command::new(program);
                c.args(program_args);
                linux_landlock::apply(&mut c, limit, abi)?;
                c
            } else if let Some(bwrap) = find_in_path("bwrap") {
                let mut c = Command::new(bwrap);
                c.args(build_bwrap_read_limit_args(limit, program, program_args));
                c
            } else {
                return Err(io::Error::other("builder read isolation unavailable"));
            }
        }
        #[cfg(target_os = "macos")]
        {
            let profile = render_builder_seatbelt_profile(limit);
            let mut c = Command::new("/usr/bin/sandbox-exec");
            c.arg("-p")
                .arg(profile)
                .arg("--")
                .arg(program)
                .args(program_args);
            c
        }
    };

    for key in [
        "PWD",
        "OLDPWD",
        "GH_TOKEN",
        "GITHUB_TOKEN",
        "AWS_ACCESS_KEY_ID",
        "AWS_SECRET_ACCESS_KEY",
        "AWS_SESSION_TOKEN",
        "NPM_TOKEN",
        "ANTHROPIC_API_KEY",
        "GEMINI_API_KEY",
        "DATABASE_URL",
    ] {
        cmd.env_remove(key);
    }
    cmd.env("TMPDIR", &limit.scratch_tmp)
        .env("TEMP", &limit.scratch_tmp)
        .env("TMP", &limit.scratch_tmp);
    Ok(cmd)
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub fn prepare_builder_command(
    _program: &str,
    _program_args: &[String],
    _limit: &BuilderReadLimit,
) -> io::Result<Command> {
    Err(io::Error::other("builder read isolation unavailable"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(target_os = "linux")]
    #[test]
    fn landlock_path_beneath_struct_matches_kernel_uapi_size() {
        assert_eq!(
            std::mem::size_of::<linux_landlock::LandlockPathBeneathAttr>(),
            12
        );
    }

    #[test]
    fn forbidden_prefix_never_exposes_home_generic_dirs_or_repo_subtrees() {
        let tmp = tempfile::tempdir().unwrap();
        let home = tmp.path().join("home");
        let repo = tmp.path().join("repo");
        let local_bin = home.join(".local/bin");
        let local_state = home.join(".local/state/pdd");
        let cargo_bin = home.join(".cargo/bin");
        let repo_bin = repo.join("bin");
        let npm_pkg = home.join(".npm-global/lib/node_modules/@openai/codex/bin");
        for d in [&local_bin, &local_state, &cargo_bin, &repo_bin, &npm_pkg] {
            fs::create_dir_all(d).unwrap();
        }
        let local_tool = local_bin.join("codex");
        let cargo_tool = cargo_bin.join("tool");
        let repo_node = repo_bin.join("node");
        let codex_js = npm_pkg.join("codex.js");
        for f in [&local_tool, &cargo_tool, &repo_node, &codex_js] {
            fs::write(f, "").unwrap();
        }

        assert!(is_forbidden_prefix(&home, Some(&home), Some(&repo)));
        assert!(is_forbidden_prefix(&repo, Some(&home), Some(&repo)));
        assert!(is_forbidden_prefix(&repo_bin, Some(&home), Some(&repo)));
        assert!(is_forbidden_prefix(&repo_node, Some(&home), Some(&repo)));
        assert!(is_forbidden_prefix(
            &home.join(".local"),
            Some(&home),
            Some(&repo)
        ));
        assert!(is_forbidden_prefix(&local_state, Some(&home), Some(&repo)));
        assert!(is_forbidden_prefix(
            &home.join(".cargo"),
            Some(&home),
            Some(&repo)
        ));

        // Tool in ~/.local/bin never widens to ~/.local (which would expose ~/.local/state/pdd).
        let mut ro = BTreeSet::new();
        add_runtime_prefix(&mut ro, &local_tool, true, Some(&home), Some(&repo));
        assert!(!ro.contains(&home.join(".local")), "{ro:?}");
        assert!(ro.contains(&local_bin), "{ro:?}");

        // Tool inside repo/bin is never added at all.
        let mut repo_ro = BTreeSet::new();
        add_runtime_prefix(&mut repo_ro, &repo_node, true, Some(&home), Some(&repo));
        assert!(repo_ro.is_empty(), "{repo_ro:?}");

        // Scoped npm package resolves to @openai/codex package root, not parent ~/.npm-global.
        let mut npm_ro = BTreeSet::new();
        add_runtime_prefix(&mut npm_ro, &codex_js, true, Some(&home), Some(&repo));
        assert!(
            npm_ro.contains(&home.join(".npm-global/lib/node_modules/@openai/codex")),
            "{npm_ro:?}"
        );
        assert!(!npm_ro.contains(&home.join(".npm-global")), "{npm_ro:?}");
    }

    #[test]
    fn seatbelt_and_bwrap_allow_copy_and_network_without_exposing_home() {
        let tmp = tempfile::tempdir().unwrap();
        let home = tmp.path().join("home");
        let repo = tmp.path().join("repo");
        let copy = tmp.path().join("jit-work/run-1");
        let scratch = tmp.path().join("jit-work/tmp-1");
        let codex_home = home.join(".codex");
        for d in [&home, &repo, &copy, &scratch, &codex_home] {
            fs::create_dir_all(d).unwrap();
        }
        let limit = BuilderReadLimit {
            copy_dir: copy.clone(),
            scratch_tmp: scratch.clone(),
            extra_ro_paths: vec![],
            extra_rw_paths: vec![codex_home.clone()],
            real_home: Some(home.clone()),
            real_repo_root: Some(repo.clone()),
        };
        let sb = render_builder_seatbelt_profile(&limit);
        assert!(sb.contains("(deny default)"));
        assert!(sb.contains("(allow network*)"));
        assert!(sb.contains(&copy.to_string_lossy().to_string()));
        assert!(sb.contains(&codex_home.to_string_lossy().to_string()));
        assert!(!sb.contains(&format!("(subpath \"{}\")", home.to_string_lossy())));
        assert!(!sb.contains(&format!("(subpath \"{}\")", repo.to_string_lossy())));

        let bwrap = build_bwrap_read_limit_args(&limit, "codex", &["exec".into()]);
        assert!(!bwrap.iter().any(|a| a == "--unshare-net"));
        assert!(bwrap.iter().any(|a| a == "--new-session"));
        assert!(bwrap.iter().any(|a| a == "--tmpfs"));
        assert!(bwrap
            .iter()
            .any(|a| a == &copy.to_string_lossy().to_string()));
        assert!(bwrap
            .iter()
            .any(|a| a == &codex_home.to_string_lossy().to_string()));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn linux_builder_read_limit_blocks_sibling_projects_and_other_proc_environ() {
        if linux_landlock::probe_abi().is_none() {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let copy = tmp.path().join("copy");
        let scratch = tmp.path().join("scratch");
        let sibling = tmp.path().join("sibling-project");
        for d in [&copy, &scratch, &sibling] {
            fs::create_dir_all(d).unwrap();
        }
        fs::write(copy.join("ok.txt"), "from-copy").unwrap();
        fs::write(sibling.join("secret.txt"), "from-sibling").unwrap();
        let parent_pid = std::process::id();
        let limit =
            resolve_builder_read_limit(&copy, &scratch, None, dirs::home_dir().as_deref(), None);
        let script = format!(
            "import os, pathlib\n\
print('copy:' + pathlib.Path({:?}).read_text())\n\
try:\n    os.listdir({:?})\n    print('LEAKED_SIBLING')\nexcept PermissionError:\n    print('sibling:BLOCKED')\n\
try:\n    pathlib.Path('/proc/{}/environ').read_bytes()\n    print('LEAKED_PROC')\nexcept PermissionError:\n    print('proc:BLOCKED')\n",
            copy.join("ok.txt").to_string_lossy(),
            sibling.to_string_lossy(),
            parent_pid,
        );
        let mut cmd = prepare_builder_command("python3", &["-c".into(), script], &limit).unwrap();
        let out = cmd.current_dir(&copy).output().unwrap();
        assert!(out.status.success(), "{out:?}");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.contains("copy:from-copy"), "{stdout}");
        assert!(stdout.contains("sibling:BLOCKED"), "{stdout}");
        assert!(stdout.contains("proc:BLOCKED"), "{stdout}");
        assert!(!stdout.contains("LEAKED"), "{stdout}");
    }
}
