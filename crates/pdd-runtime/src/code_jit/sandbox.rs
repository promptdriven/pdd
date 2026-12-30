// Prompt: prompts/cli/code-space-jit-promote.prompt.md

//! Workspace-scoped file, environment, and network isolation for the Code-Space JIT
//! builder, hosted inference step, and generated build commands.
//!
//! Three strict isolation modes:
//! - Builder mode (`resolve_builder_read_limit`): read-only `copy_dir`, private `scratch_tmp`,
//!   minimal allowlisted env (zero ambient credentials), ZERO outbound network across all backends.
//! - Build mode (`resolve_build_sandbox`): writable `copy_dir`, private `scratch_tmp`,
//!   credential-free isolated dependency cache for locked crates, minimal allowlisted env,
//!   ZERO outbound network across all backends.
//! - Hosted inference mode (`resolve_hosted_inference_sandbox`): runs the built-in `codex exec`
//!   in an **EMPTY** temporary directory with ZERO filesystem access to `copy_dir`, live repo,
//!   sibling projects, or `$HOME` (only `CODEX_HOME` + narrowed runtimes), receiving a bounded
//!   secret-stripped project context via stdin, with network limited strictly to HTTPS/DNS egress.

use std::{
    collections::BTreeSet,
    env, fs, io,
    path::{Path, PathBuf},
    process::Command,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NetworkPolicy {
    /// Deny all outbound and inbound network access (builder and generated build commands).
    DenyAll,
    /// Allow only HTTPS (TCP 443) and DNS (53) egress for built-in hosted inference running in
    /// an empty directory with zero repository or host filesystem access.
    HostedInferenceHttpsOnly,
    /// Allow binding and connecting on a single local loopback TCP port (for sandboxed HTTP Story
    /// verification targets) while denying all external network, UDP/raw/Unix sockets, and host paths.
    LoopbackTcpPort(u16),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum ProcessSpawnPolicy {
    /// Allow subprocess spawning (used by build tools and compilers).
    #[default]
    Allow,
    /// Deny spawning any child process while permitting in-process runtime threads
    /// (used by shared `DoorPool` guest execution).
    DenyChildProcesses,
}

#[derive(Debug, Clone)]
pub struct BuilderReadLimit {
    pub copy_dir: PathBuf,
    pub scratch_tmp: PathBuf,
    pub extra_ro_paths: Vec<PathBuf>,
    pub extra_rw_paths: Vec<PathBuf>,
    pub real_home: Option<PathBuf>,
    pub real_repo_root: Option<PathBuf>,
    pub writable_copy: bool,
    pub network_policy: NetworkPolicy,
    pub process_spawn_policy: ProcessSpawnPolicy,
    pub allowed_exec_paths: Vec<PathBuf>,
    pub working_dir: Option<PathBuf>,
    pub codex_home: Option<PathBuf>,
    pub rustup_home: Option<PathBuf>,
    pub extra_env: Vec<(String, String)>,
}

/// A sandboxed Door `Command` ready to spawn, carrying any Linux `bwrap --seccomp` pipe
/// descriptor until `spawn()` completes and recording whether Unix process-group setup
/// (`setpgid`) has already been installed before seccomp.
pub struct PreparedDoorCommand {
    pub command: Command,
    pub pgid_configured: bool,
    pub deny_child_processes: bool,
    #[cfg(target_os = "linux")]
    _seccomp_pipe_rx: Option<std::os::unix::io::OwnedFd>,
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
                    | "/usr"
                    | "/usr/local"
                    | "/opt"
                    | "/opt/homebrew"
                    | "/opt/local"
                    | "/etc"
                    | "/private/etc"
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
                    ".kube",
                    ".docker",
                ] {
                    let s = h.join(sensitive);
                    if raw == s {
                        return true;
                    }
                    if matches!(
                        sensitive,
                        ".local/share"
                            | ".local/state"
                            | ".ssh"
                            | ".aws"
                            | ".gnupg"
                            | ".kube"
                            | ".docker"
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

fn is_standard_system_prefix(dir: &Path) -> bool {
    let canon = canonical_or_self(dir);
    [dir, canon.as_path()].iter().any(|raw| {
        matches!(
            raw.to_str(),
            Some("/usr" | "/usr/local" | "/opt/homebrew" | "/opt/local")
        )
    })
}

fn has_strong_project_marker(dir: &Path) -> bool {
    const STRONG_PROJECT_MARKERS: &[&str] = &[
        ".git",
        "pdd.json",
        "prompts",
        "Cargo.toml",
        "package.json",
        "tsconfig.json",
        "pyproject.toml",
        "setup.py",
        "requirements.txt",
        ".venv",
        "go.mod",
        "Gemfile",
        "Package.swift",
        "pom.xml",
        "build.gradle",
        "build.gradle.kts",
        "CMakeLists.txt",
        ".env",
        ".npmrc",
        "Makefile",
    ];
    STRONG_PROJECT_MARKERS.iter().any(|m| {
        match fs::symlink_metadata(dir.join(m)) {
            Ok(_) => true,
            Err(e) if e.kind() == io::ErrorKind::NotFound => false,
            Err(_) => true, // fail closed on unreadable markers
        }
    })
}

fn is_go_toolchain_root(dir: &Path) -> bool {
    if has_strong_project_marker(dir) {
        return false;
    }
    let has_go_bin = dir.join("bin/go").is_file() || dir.join("bin/go.exe").is_file();
    has_go_bin
        && dir.join("VERSION").is_file()
        && dir.join("pkg").is_dir()
        && dir.join("src/runtime").is_dir()
}

fn has_non_empty_src_dir(dir: &Path) -> bool {
    let src = dir.join("src");
    let Ok(meta) = fs::symlink_metadata(&src) else {
        return false;
    };
    if meta.file_type().is_symlink() {
        return true;
    }
    if !meta.is_dir() {
        return false;
    }
    match fs::read_dir(&src) {
        Ok(mut it) => it.next().is_some(),
        Err(_) => true,
    }
}

fn looks_like_project_root(dir: &Path) -> bool {
    // Standard FHS / OS installation prefixes (e.g. `/usr`, `/usr/local` with Debian/Ubuntu/Docker's
    // default `/usr/local/src`, `/opt/homebrew`) and language-toolchain roots (e.g. `/usr/local/go`)
    // must never be misclassified as user project roots just because `src/` exists.
    if is_standard_system_prefix(dir) || is_go_toolchain_root(dir) {
        return false;
    }
    if has_strong_project_marker(dir) {
        return true;
    }
    has_non_empty_src_dir(dir)
}

fn is_conda_toolchain_root(dir: &Path) -> bool {
    if has_strong_project_marker(dir) || has_non_empty_src_dir(dir) {
        return false;
    }
    dir.join("conda-meta").is_dir() && dir.join("bin").is_dir() && dir.join("lib").is_dir()
}

fn is_known_toolchain_prefix(dir: &Path) -> bool {
    if is_go_toolchain_root(dir) {
        return true;
    }
    if looks_like_project_root(dir) {
        return false;
    }
    if is_conda_toolchain_root(dir) {
        return true;
    }
    if dir.starts_with("/opt/homebrew/Cellar")
        || dir.starts_with("/opt/homebrew/opt")
        || dir.starts_with("/usr/local/Cellar")
        || dir.starts_with("/usr/local/opt")
    {
        return true;
    }
    dir.components().any(|c| {
        matches!(
            c.as_os_str().to_str(),
            Some(
                "Cellar"
                    | "toolchains"
                    | "hostedtoolcache"
                    | "versions"
                    | ".nvm"
                    | ".fnm"
                    | ".volta"
                    | ".pyenv"
                    | ".rustup"
                    | ".asdf"
                    | ".mise"
                    | ".sdkman"
                    | "jvm"
                    | "JavaVirtualMachines"
                    | "Python.framework"
                    | "openjdk"
                    | "dotnet"
            )
        )
    })
}

fn is_user_tool_bin_dir(parent: &Path, real_home: Option<&Path>) -> bool {
    let parent_c = canonical_or_self(parent);
    if parent_c.file_name().and_then(|s| s.to_str()) == Some("bin")
        && parent_c
            .parent()
            .and_then(|p| p.file_name())
            .and_then(|s| s.to_str())
            .is_some_and(|n| matches!(n, ".cargo" | ".volta" | ".rustup"))
    {
        return true;
    }
    let Some(home) = real_home else {
        return false;
    };
    let home_c = canonical_or_self(home);
    for h in [home, home_c.as_path()] {
        for allowed in [".local/bin", ".cargo/bin", ".volta/bin", ".pyenv/shims"] {
            let target = h.join(allowed);
            if parent == target || parent_c == target {
                return true;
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

fn is_path_inside_repo(candidate: &Path, real_repo_root: Option<&Path>) -> bool {
    let Some(repo) = real_repo_root else {
        return false;
    };
    let canon = canonical_or_self(candidate);
    let repo_c = canonical_or_self(repo);
    candidate.starts_with(repo)
        || candidate.starts_with(&repo_c)
        || canon.starts_with(repo)
        || canon.starts_with(&repo_c)
}

fn find_in_path_list_safe(
    program: &str,
    path_var: Option<&std::ffi::OsStr>,
    real_repo_root: Option<&Path>,
) -> Option<PathBuf> {
    let direct = Path::new(program);
    if direct.components().count() > 1 {
        if direct.is_absolute() && direct.is_file() && !is_path_inside_repo(direct, real_repo_root)
        {
            return Some(direct.to_path_buf());
        }
        return None;
    }
    let path_var = path_var?;
    for dir in env::split_paths(path_var) {
        if !dir.is_absolute() || is_path_inside_repo(&dir, real_repo_root) {
            continue;
        }
        let parent_is_project = dir
            .parent()
            .filter(|p| *p != Path::new("/"))
            .is_some_and(looks_like_project_root);
        if looks_like_project_root(&dir) || parent_is_project {
            continue;
        }
        let candidate = dir.join(program);
        if candidate.is_file() && !is_path_inside_repo(&candidate, real_repo_root) {
            return Some(candidate);
        }
    }
    None
}

fn find_in_path_safe(program: &str, real_repo_root: Option<&Path>) -> Option<PathBuf> {
    let path_var = env::var_os("PATH");
    find_in_path_list_safe(program, path_var.as_deref(), real_repo_root)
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
            if let Some(grandparent) = parent.parent() {
                if !is_forbidden_prefix(grandparent, real_home, real_repo_root)
                    && is_known_toolchain_prefix(grandparent)
                {
                    let is_go_root = is_go_toolchain_root(grandparent);
                    for sub in [
                        "bin",
                        "lib",
                        "lib64",
                        "libexec",
                        "share",
                        "include",
                        "conf",
                        "Resources",
                        "Frameworks",
                    ] {
                        let subdir = grandparent.join(sub);
                        if subdir.is_dir() {
                            push_safe_ro(set, subdir, real_home, real_repo_root);
                        }
                    }
                    if is_go_root {
                        for sub in ["pkg", "src"] {
                            let subdir = grandparent.join(sub);
                            if subdir.is_dir() {
                                push_safe_ro(set, subdir, real_home, real_repo_root);
                            }
                        }
                        for file in ["VERSION", "go.env"] {
                            let f = grandparent.join(file);
                            if f.is_file() {
                                push_safe_ro(set, f, real_home, real_repo_root);
                            }
                        }
                    }
                    return;
                }
            }
            if is_user_tool_bin_dir(parent, real_home) {
                push_safe_ro(set, parent.to_path_buf(), real_home, real_repo_root);
            }
            return;
        }
        if is_known_toolchain_prefix(parent)
            && !is_forbidden_prefix(parent, real_home, real_repo_root)
        {
            push_safe_ro(set, parent.to_path_buf(), real_home, real_repo_root);
        }
    }
}

/// Resolve the minimal read-only runtime paths and zero-network isolation for a custom
/// builder executable running against `copy_dir`.
pub fn resolve_builder_read_limit(
    copy_dir: &Path,
    scratch_tmp: &Path,
    builder_bin: Option<&Path>,
    real_home: Option<&Path>,
    real_repo_root: Option<&Path>,
) -> BuilderReadLimit {
    let mut ro = BTreeSet::new();

    if let Some(bin) = builder_bin {
        add_runtime_prefix(&mut ro, bin, false, real_home, real_repo_root);
        for tool in ["node", "python3", "python"] {
            if let Some(found) = find_in_path_safe(tool, real_repo_root) {
                add_runtime_prefix(&mut ro, &found, true, real_home, real_repo_root);
            }
        }
    } else {
        for tool in ["codex", "node", "python3", "python"] {
            if let Some(found) = find_in_path_safe(tool, real_repo_root) {
                add_runtime_prefix(&mut ro, &found, true, real_home, real_repo_root);
            }
        }
    }

    BuilderReadLimit {
        copy_dir: canonical_or_self(copy_dir),
        scratch_tmp: canonical_or_self(scratch_tmp),
        extra_ro_paths: ro.into_iter().collect(),
        extra_rw_paths: Vec::new(),
        real_home: real_home.map(Path::to_path_buf),
        real_repo_root: real_repo_root.map(Path::to_path_buf),
        writable_copy: false,
        network_policy: NetworkPolicy::DenyAll,
        process_spawn_policy: ProcessSpawnPolicy::Allow,
        allowed_exec_paths: Vec::new(),
        working_dir: None,
        codex_home: None,
        rustup_home: None,
        extra_env: Vec::new(),
    }
}

/// Resolve sandbox grants for the default built-in hosted inference step (`codex exec`):
/// - Runs inside `empty_work_dir` (ZERO access to `copy_dir`, live repo, sibling projects,
///   or `$HOME`!).
/// - Receives ONLY bounded, secret-stripped project context over stdin.
/// - Permits HTTPS/DNS egress (`HostedInferenceHttpsOnly`) and `CODEX_HOME` sign-in state
///   so default hosted generation actually works without risking host/repo exfiltration.
pub fn resolve_hosted_inference_sandbox(
    empty_work_dir: &Path,
    scratch_tmp: &Path,
    real_home: Option<&Path>,
    real_repo_root: Option<&Path>,
) -> io::Result<BuilderReadLimit> {
    let mut ro = BTreeSet::new();

    for tool in ["codex", "node"] {
        if let Some(found) = find_in_path_safe(tool, real_repo_root) {
            add_runtime_prefix(&mut ro, &found, true, real_home, real_repo_root);
        }
    }
    // Never grant access to host `~/.codex` as a directory and NEVER copy credential files
    // into scratch state (P1-11). Create an isolated `0700` scratch `CODEX_HOME` and expose
    // ONLY the host `auth.json` via a read-only symlink + single-file read-only sandbox grant.
    let host_codex_home = env::var_os("CODEX_HOME")
        .map(PathBuf::from)
        .filter(|p| !p.as_os_str().is_empty())
        .or_else(|| real_home.map(|h| h.join(".codex")));
    let scratch_codex_home = canonical_or_self(scratch_tmp).join("codex-home");
    fs::create_dir_all(&scratch_codex_home)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&scratch_codex_home, fs::Permissions::from_mode(0o700))?;
    }
    if let Some(dir) = host_codex_home {
        if dir.is_dir() {
            if is_forbidden_prefix(&dir, real_home, real_repo_root) {
                return Err(io::Error::other(
                    "hosted inference CODEX_HOME overlaps forbidden directory",
                ));
            }
            let auth_src = dir.join("auth.json");
            match fs::symlink_metadata(&auth_src) {
                Ok(meta) => {
                    if !meta.is_file() || meta.len() > 64 * 1024 {
                        return Err(io::Error::other(
                            "hosted inference auth.json must be a bounded regular file",
                        ));
                    }
                    let auth_canon = fs::canonicalize(&auth_src)?;
                    if is_path_inside_repo(&auth_canon, real_repo_root) {
                        return Err(io::Error::other(
                            "hosted inference auth.json cannot reside inside repository",
                        ));
                    }
                    #[cfg(unix)]
                    {
                        let auth_link = scratch_codex_home.join("auth.json");
                        if auth_link.symlink_metadata().is_ok() {
                            fs::remove_file(&auth_link)?;
                        }
                        std::os::unix::fs::symlink(&auth_canon, &auth_link)?;
                    }
                    // Grant ONLY this single regular file read-only (never its parent dir).
                    ro.insert(auth_canon);
                }
                Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                Err(e) => return Err(e),
            }
        }
    }

    Ok(BuilderReadLimit {
        copy_dir: canonical_or_self(empty_work_dir),
        scratch_tmp: canonical_or_self(scratch_tmp),
        extra_ro_paths: ro.into_iter().collect(),
        extra_rw_paths: Vec::new(),
        real_home: real_home.map(Path::to_path_buf),
        real_repo_root: real_repo_root.map(Path::to_path_buf),
        writable_copy: false,
        network_policy: NetworkPolicy::HostedInferenceHttpsOnly,
        process_spawn_policy: ProcessSpawnPolicy::Allow,
        allowed_exec_paths: Vec::new(),
        working_dir: None,
        codex_home: Some(scratch_codex_home),
        rustup_home: None,
        extra_env: Vec::new(),
    })
}

const CRATES_IO_SOURCE: &str = "registry+https://github.com/rust-lang/crates.io-index";
const MAX_CRATE_TARBALL_BYTES: u64 = 64 * 1024 * 1024;
const MAX_CRATE_EXTRACTED_BYTES: u64 = 256 * 1024 * 1024;

fn is_crates_io_cache_dir_name(name: &str) -> bool {
    name.starts_with("index.crates.io-") || name == "github.com-1ecc6299db9ec823"
}

fn sha256_hex(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    hex::encode(Sha256::digest(bytes))
}

fn parse_tar_octal(field: &[u8]) -> Option<u64> {
    let trimmed = std::str::from_utf8(field)
        .ok()?
        .trim_matches(|c: char| c == '\0' || c == ' ');
    if trimmed.is_empty() {
        return Some(0);
    }
    u64::from_str_radix(trimmed, 8).ok()
}

fn verify_tar_header_checksum(header: &[u8; 512]) -> bool {
    let Some(expected) = parse_tar_octal(&header[148..156]) else {
        return false;
    };
    let mut unsigned_sum: u64 = 0;
    let mut signed_sum: i64 = 0;
    for (idx, &b) in header.iter().enumerate() {
        let effective = if (148..156).contains(&idx) { b' ' } else { b };
        unsigned_sum += effective as u64;
        signed_sum += (effective as i8) as i64;
    }
    unsigned_sum == expected || (signed_sum >= 0 && signed_sum as u64 == expected)
}

fn read_cstr(bytes: &[u8]) -> Option<String> {
    let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
    std::str::from_utf8(&bytes[..end]).ok().map(str::to_owned)
}

fn parse_pax_path(data: &[u8]) -> Option<String> {
    // PAX record lengths are byte counts (`<len> <key>=<value>\n`); slice strictly in byte
    // space with bounds checks so malformed lengths or multi-byte UTF-8 boundaries never panic (P2-5).
    let mut rest = data;
    while !rest.is_empty() {
        let space = rest.iter().position(|&b| b == b' ')?;
        let len_bytes = rest.get(..space)?;
        let len: usize = std::str::from_utf8(len_bytes).ok()?.parse().ok()?;
        if len <= space + 1 || len > rest.len() {
            return None;
        }
        let record = rest.get(space + 1..len)?;
        if let Some(val) = record.strip_prefix(b"path=") {
            let trimmed = val.strip_suffix(b"\n")?;
            return std::str::from_utf8(trimmed).ok().map(str::to_owned);
        }
        rest = rest.get(len..)?;
    }
    None
}

fn safe_crate_rel_path(raw: &str, expected_prefix: &str) -> Option<String> {
    let stripped = raw.trim_start_matches("./").strip_prefix(expected_prefix)?;
    if stripped.is_empty() {
        return None;
    }
    if stripped.starts_with('/') || stripped.contains('\\') || stripped.contains('\0') {
        return None;
    }
    let mut clean_parts = Vec::new();
    for part in stripped.split('/') {
        if part.is_empty() || part == "." {
            continue;
        }
        if part == ".." {
            return None;
        }
        clean_parts.push(part);
    }
    if clean_parts.is_empty() {
        return None;
    }
    Some(clean_parts.join("/"))
}

/// Extract a SHA-256-verified `.crate` gzip-tarball into `dst_dir`, rejecting symlinks,
/// hardlinks, special files, and path traversal, and returning real per-file SHA-256 digests
/// for `.cargo-checksum.json`.
fn extract_verified_crate_tarball(
    crate_bytes: &[u8],
    expected_folder: &str,
    dst_dir: &Path,
) -> io::Result<std::collections::BTreeMap<String, String>> {
    use std::io::Read;
    let mut decoder = flate2::read::GzDecoder::new(crate_bytes);
    let mut tar_bytes = Vec::new();
    let mut limited = (&mut decoder).take(MAX_CRATE_EXTRACTED_BYTES + 1);
    limited.read_to_end(&mut tar_bytes)?;
    if tar_bytes.len() as u64 > MAX_CRATE_EXTRACTED_BYTES {
        return Err(io::Error::other(
            "crate archive exceeds maximum unpacked size",
        ));
    }

    let expected_prefix = format!("{expected_folder}/");
    let mut files = std::collections::BTreeMap::new();
    let mut offset = 0usize;
    let mut pax_override_path: Option<String> = None;
    let mut gnu_long_name: Option<String> = None;

    fs::create_dir_all(dst_dir)?;
    while offset + 512 <= tar_bytes.len() {
        let header: &[u8; 512] = tar_bytes[offset..offset + 512]
            .try_into()
            .map_err(|_| io::Error::other("short tar header"))?;
        if header.iter().all(|&b| b == 0) {
            break;
        }
        if !verify_tar_header_checksum(header) {
            return Err(io::Error::other("invalid tar header checksum"));
        }
        let size = parse_tar_octal(&header[124..136])
            .ok_or_else(|| io::Error::other("invalid tar entry size"))? as usize;
        let typeflag = header[156];
        let data_start = offset + 512;
        let data_end = data_start
            .checked_add(size)
            .filter(|&end| end <= tar_bytes.len())
            .ok_or_else(|| io::Error::other("truncated tar entry"))?;
        let data = &tar_bytes[data_start..data_end];
        let padded = size.div_ceil(512) * 512;
        offset = data_start
            .checked_add(padded)
            .ok_or_else(|| io::Error::other("tar offset overflow"))?;

        match typeflag {
            b'x' => {
                pax_override_path = parse_pax_path(data);
                continue;
            }
            b'g' => continue,
            b'L' => {
                gnu_long_name = read_cstr(data);
                continue;
            }
            b'0' | b'\0' | b'5' => {}
            _ => {
                return Err(io::Error::other(format!(
                    "disallowed tar entry type in crate archive: {typeflag}"
                )));
            }
        }

        let raw_name = if let Some(p) = pax_override_path.take().or_else(|| gnu_long_name.take()) {
            p
        } else {
            let name = read_cstr(&header[0..100])
                .ok_or_else(|| io::Error::other("non-utf8 tar entry name"))?;
            let prefix = read_cstr(&header[345..500]).unwrap_or_default();
            if prefix.is_empty() {
                name
            } else {
                format!("{prefix}/{name}")
            }
        };

        if typeflag == b'5' {
            if let Some(rel) = safe_crate_rel_path(&raw_name, &expected_prefix) {
                fs::create_dir_all(dst_dir.join(&rel))?;
            }
            continue;
        }

        let rel = safe_crate_rel_path(&raw_name, &expected_prefix)
            .ok_or_else(|| io::Error::other("unsafe path inside crate archive"))?;
        let out_path = dst_dir.join(&rel);
        if let Some(parent) = out_path.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&out_path, data)?;
        files.insert(rel, sha256_hex(data));
    }

    if files.is_empty() {
        return Err(io::Error::other("crate archive contained no files"));
    }
    Ok(files)
}

/// Populate a credential-free, offline vendor directory inside `scratch_cargo_home` containing
/// ONLY exact locked crates.io `.crate` tarballs from the canonical crates.io cache directory
/// whose actual SHA-256 matches `copy_dir/Cargo.lock`, unpacked with real per-file SHA-256
/// checksums (never exposing `~/.cargo/credentials*` or trusting unverified `registry/src`).
fn populate_offline_cargo_vendor(
    copy_dir: &Path,
    scratch_cargo_home: &Path,
    host_cargo_home: Option<&Path>,
) {
    let lock_path = copy_dir.join("Cargo.lock");
    let Ok(lock_text) = fs::read_to_string(&lock_path) else {
        return;
    };
    let Some(host_cargo) = host_cargo_home else {
        return;
    };
    let registry_cache = host_cargo.join("registry/cache");
    if !registry_cache.is_dir() {
        return;
    }
    let needed = parse_cargo_lock_crates_io(&lock_text);
    if needed.is_empty() {
        return;
    }
    let Ok(index_dirs) = fs::read_dir(&registry_cache) else {
        return;
    };
    let crates_io_cache_roots: Vec<PathBuf> = index_dirs
        .flatten()
        .filter(|e| {
            e.file_type().is_ok_and(|t| t.is_dir())
                && e.file_name()
                    .to_str()
                    .is_some_and(is_crates_io_cache_dir_name)
        })
        .map(|e| e.path())
        .collect();
    if crates_io_cache_roots.is_empty() {
        return;
    }
    let vendor_dir = scratch_cargo_home.join("vendor");
    let mut vendored_any = false;
    for (name, version, expected_checksum) in &needed {
        let folder = format!("{name}-{version}");
        let crate_file = format!("{folder}.crate");
        let dst = vendor_dir.join(&folder);
        if dst.exists() {
            continue;
        }
        for idx in &crates_io_cache_roots {
            let tarball = idx.join(&crate_file);
            let Ok(meta) = fs::symlink_metadata(&tarball) else {
                continue;
            };
            if !meta.is_file() || meta.len() > MAX_CRATE_TARBALL_BYTES {
                continue;
            }
            let Ok(bytes) = fs::read(&tarball) else {
                continue;
            };
            // Cryptographically verify exact package identity against Cargo.lock's SHA-256.
            if sha256_hex(&bytes) != *expected_checksum {
                continue;
            }
            match extract_verified_crate_tarball(&bytes, &folder, &dst) {
                Ok(file_hashes) => {
                    let checksum_json = serde_json::json!({
                        "files": file_hashes,
                        "package": expected_checksum,
                    });
                    if let Ok(body) = serde_json::to_vec(&checksum_json) {
                        if fs::write(dst.join(".cargo-checksum.json"), body).is_ok() {
                            vendored_any = true;
                            break;
                        }
                    }
                    let _ = fs::remove_dir_all(&dst);
                }
                Err(_) => {
                    let _ = fs::remove_dir_all(&dst);
                }
            }
        }
    }
    if vendored_any {
        let vendor_escaped = vendor_dir
            .to_string_lossy()
            .replace('\\', "\\\\")
            .replace('"', "\\\"");
        let cfg = format!(
            "[source.crates-io]\nreplace-with = \"pdd-local-vendor\"\n\n[source.pdd-local-vendor]\ndirectory = \"{vendor_escaped}\"\n"
        );
        let _ = fs::write(scratch_cargo_home.join("config.toml"), cfg);
    }
}

fn parse_cargo_lock_crates_io(lock_text: &str) -> Vec<(String, String, String)> {
    let mut out = Vec::new();
    let mut in_package = false;
    let mut name: Option<String> = None;
    let mut version: Option<String> = None;
    let mut source: Option<String> = None;
    let mut checksum: Option<String> = None;
    let flush = |out: &mut Vec<(String, String, String)>,
                 name: &mut Option<String>,
                 version: &mut Option<String>,
                 source: &mut Option<String>,
                 checksum: &mut Option<String>| {
        let (n, v, s, c) = (name.take(), version.take(), source.take(), checksum.take());
        let (Some(n), Some(v), Some(s), Some(c)) = (n, v, s, c) else {
            return;
        };
        if s != CRATES_IO_SOURCE {
            return;
        }
        let safe_name = !n.is_empty()
            && n.chars()
                .all(|ch| ch.is_ascii_alphanumeric() || matches!(ch, '-' | '_'));
        let safe_ver = !v.is_empty()
            && v.chars()
                .all(|ch| ch.is_ascii_alphanumeric() || matches!(ch, '.' | '-' | '+'))
            && !v.contains("..");
        let safe_chk = c.len() == 64 && c.chars().all(|ch| ch.is_ascii_hexdigit());
        if safe_name && safe_ver && safe_chk {
            out.push((n, v, c.to_ascii_lowercase()));
        }
    };
    for raw_line in lock_text.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if line.starts_with('[') {
            if in_package {
                flush(
                    &mut out,
                    &mut name,
                    &mut version,
                    &mut source,
                    &mut checksum,
                );
            }
            in_package = line == "[[package]]";
            continue;
        }
        if !in_package {
            continue;
        }
        let Some((k, v)) = line.split_once('=') else {
            continue;
        };
        let key = k.trim();
        let val = v.trim();
        if let Some(unquoted) = val.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
            match key {
                "name" => name = Some(unquoted.to_owned()),
                "version" => version = Some(unquoted.to_owned()),
                "source" => source = Some(unquoted.to_owned()),
                "checksum" => checksum = Some(unquoted.to_owned()),
                _ => {}
            }
        }
    }
    if in_package {
        flush(
            &mut out,
            &mut name,
            &mut version,
            &mut source,
            &mut checksum,
        );
    }
    out
}

/// Resolve sandbox grants for running a generated build command (such as `cargo build`,
/// `tsc`, or `go build`) inside the throwaway `copy_dir`.
///
/// `copy_dir` and `scratch_tmp` are writable; host `$HOME`, live repo, sibling projects,
/// ambient credentials, and outbound network remain strictly blocked.
pub fn resolve_build_sandbox(
    copy_dir: &Path,
    scratch_tmp: &Path,
    program: &str,
    real_home: Option<&Path>,
    real_repo_root: Option<&Path>,
) -> BuilderReadLimit {
    let mut ro = BTreeSet::new();
    let mut rustup_home = None;
    let mut extra_env = Vec::new();

    if let Some(found) = find_in_path_safe(program, real_repo_root) {
        add_runtime_prefix(&mut ro, &found, true, real_home, real_repo_root);
    }

    let base_name = Path::new(program)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or(program)
        .to_ascii_lowercase();
    let base_name = base_name
        .strip_suffix(".exe")
        .or_else(|| base_name.strip_suffix(".cmd"))
        .unwrap_or(&base_name);

    let copy_canon = canonical_or_self(copy_dir);
    let scratch_canon = canonical_or_self(scratch_tmp);

    if matches!(base_name, "cargo" | "rustc") {
        let mut cargo_bin_path: Option<PathBuf> = None;
        for tool in ["cargo", "rustc", "cc", "gcc", "clang", "ld", "ar"] {
            if let Some(found) = find_in_path_safe(tool, real_repo_root) {
                if tool == "cargo" {
                    cargo_bin_path = Some(found.clone());
                }
                add_runtime_prefix(&mut ro, &found, true, real_home, real_repo_root);
            }
        }
        let derived_dot_cargo = cargo_bin_path.as_deref().and_then(|p| {
            let c = canonical_or_self(p);
            let dot_cargo = c.parent()?.parent()?;
            (dot_cargo.file_name().and_then(|s| s.to_str()) == Some(".cargo"))
                .then(|| dot_cargo.to_path_buf())
        });
        let derived_rustup = derived_dot_cargo.as_deref().and_then(|dot_cargo| {
            let candidate = dot_cargo.parent()?.join(".rustup");
            candidate.is_dir().then_some(candidate)
        });
        let candidate_rustup = env::var_os("RUSTUP_HOME")
            .map(PathBuf::from)
            .filter(|p| p.is_absolute() && p.is_dir())
            .or_else(|| real_home.map(|h| h.join(".rustup")).filter(|p| p.is_dir()))
            .or(derived_rustup);
        if let Some(rh) = candidate_rustup {
            if rh.is_dir() && !is_forbidden_prefix(&rh, real_home, real_repo_root) {
                let rh_c = canonical_or_self(&rh);
                let settings = rh_c.join("settings.toml");
                if settings.is_file() {
                    push_safe_ro(&mut ro, settings, real_home, real_repo_root);
                }
                let toolchains = rh_c.join("toolchains");
                if toolchains.is_dir() {
                    push_safe_ro(&mut ro, toolchains, real_home, real_repo_root);
                }
                rustup_home = Some(rh_c);
            }
        }
        let host_cargo_home = env::var_os("CARGO_HOME")
            .map(PathBuf::from)
            .filter(|p| p.is_absolute() && p.is_dir())
            .or_else(|| real_home.map(|h| h.join(".cargo")).filter(|p| p.is_dir()))
            .or(derived_dot_cargo);
        let cargo_home = scratch_canon.join("cargo-home");
        let _ = fs::create_dir_all(&cargo_home);
        populate_offline_cargo_vendor(&copy_canon, &cargo_home, host_cargo_home.as_deref());
        extra_env.push((
            "CARGO_HOME".into(),
            cargo_home.to_string_lossy().into_owned(),
        ));
        extra_env.push((
            "CARGO_TARGET_DIR".into(),
            copy_canon.join("target").to_string_lossy().into_owned(),
        ));
        extra_env.push(("CARGO_NET_OFFLINE".into(), "true".into()));
    } else if matches!(
        base_name,
        "node" | "npm" | "pnpm" | "yarn" | "tsc" | "tsx" | "vite" | "esbuild" | "bun" | "deno"
    ) {
        for tool in ["node", "npm", "pnpm", "yarn", "tsc", "tsx", "bun", "deno"] {
            if let Some(found) = find_in_path_safe(tool, real_repo_root) {
                add_runtime_prefix(&mut ro, &found, true, real_home, real_repo_root);
            }
        }
        let npm_cache = scratch_canon.join("npm-cache");
        let _ = fs::create_dir_all(&npm_cache);
        extra_env.push((
            "npm_config_cache".into(),
            npm_cache.to_string_lossy().into_owned(),
        ));
        extra_env.push(("npm_config_offline".into(), "true".into()));
    } else if base_name.starts_with("go") {
        let gocache = scratch_canon.join("go-cache");
        let gopath = scratch_canon.join("gopath");
        let _ = fs::create_dir_all(&gocache);
        let _ = fs::create_dir_all(&gopath);
        extra_env.push(("GOCACHE".into(), gocache.to_string_lossy().into_owned()));
        extra_env.push(("GOPATH".into(), gopath.to_string_lossy().into_owned()));
        extra_env.push(("GOPROXY".into(), "off".into()));
    } else if base_name.starts_with("python") || matches!(base_name, "uv" | "poetry" | "pytest") {
        for tool in ["python3", "python"] {
            if let Some(found) = find_in_path_safe(tool, real_repo_root) {
                add_runtime_prefix(&mut ro, &found, true, real_home, real_repo_root);
            }
        }
        extra_env.push(("PYTHONDONTWRITEBYTECODE".into(), "1".into()));
    } else {
        for tool in [
            "cc", "c++", "gcc", "g++", "clang", "clang++", "ld", "ar", "make", "ninja",
        ] {
            if let Some(found) = find_in_path_safe(tool, real_repo_root) {
                add_runtime_prefix(&mut ro, &found, true, real_home, real_repo_root);
            }
        }
    }

    // Make the copied workspace READ-ONLY during build execution so prompts, contracts,
    // Stories, scenarios, `pdd.json`, source files, and `.pdd/` are kernel-enforced immutable
    // (P1-1). Grant write access ONLY to designated build-output directories that contain no
    // pre-existing tracked source/config inputs, plus `scratch_tmp`.
    let mut rw_build_dirs = BTreeSet::new();
    for out_dir in ["target", "build", "dist", ".build", "out", "bin"] {
        let candidate = copy_canon.join(out_dir);
        match fs::symlink_metadata(&candidate) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                if fs::create_dir(&candidate).is_ok() {
                    rw_build_dirs.insert(candidate);
                }
            }
            Ok(meta) if meta.is_dir() => {
                // `target` is excluded from `jit_safe_path` so it never holds tracked source inputs;
                // other output dirs are granted writable only when empty (no tracked inputs).
                if out_dir == "target"
                    || fs::read_dir(&candidate)
                        .ok()
                        .is_some_and(|mut it| it.next().is_none())
                {
                    rw_build_dirs.insert(candidate);
                }
            }
            _ => {}
        }
    }

    BuilderReadLimit {
        copy_dir: copy_canon,
        scratch_tmp: scratch_canon,
        extra_ro_paths: ro.into_iter().collect(),
        extra_rw_paths: rw_build_dirs.into_iter().collect(),
        real_home: real_home.map(Path::to_path_buf),
        real_repo_root: real_repo_root.map(Path::to_path_buf),
        writable_copy: false,
        network_policy: NetworkPolicy::DenyAll,
        process_spawn_policy: ProcessSpawnPolicy::Allow,
        allowed_exec_paths: Vec::new(),
        working_dir: None,
        codex_home: None,
        rustup_home,
        extra_env,
    }
}

fn find_enclosing_python_framework(path: &Path) -> Option<PathBuf> {
    let mut cur = Some(path);
    while let Some(p) = cur {
        if p.file_name().and_then(|s| s.to_str()) == Some("Python.framework") && p.is_dir() {
            return Some(p.to_path_buf());
        }
        cur = p.parent();
    }
    None
}

fn parse_shebang_line(path: &Path) -> Option<Vec<String>> {
    use std::io::Read;
    let mut f = fs::File::open(path).ok()?;
    let mut buf = [0u8; 256];
    let n = f.read(&mut buf).ok()?;
    let line = std::str::from_utf8(&buf[..n]).ok()?.lines().next()?;
    let rest = line.strip_prefix("#!")?.trim();
    if rest.is_empty() {
        return None;
    }
    let parts: Vec<String> = rest.split_whitespace().map(ToOwned::to_owned).collect();
    if parts.is_empty() {
        None
    } else {
        Some(parts)
    }
}

/// Resolve OS-enforced sandbox grants for a shared `DoorPool` guest process:
/// - `worktree` is mounted strictly READ-ONLY (`writable_copy: false`).
/// - ONLY `scratch_tmp` is writable (blocking writes to `/tmp/outside-escape`, `../sibling`,
///   `$HOME`, and project source files).
/// - ALL network sockets (outbound and inbound) are denied (`NetworkPolicy::DenyAll`).
/// - Spawning child processes is denied (`ProcessSpawnPolicy::DenyChildProcesses`) while
///   in-process runtime threads remain permitted.
pub fn resolve_door_sandbox(
    worktree: &Path,
    scratch_tmp: &Path,
    program: &Path,
    extra_ro_files: &[PathBuf],
    real_home: Option<&Path>,
) -> BuilderReadLimit {
    let worktree_canon = canonical_or_self(worktree);
    let scratch_canon = canonical_or_self(scratch_tmp);
    let program_canon = canonical_or_self(program);
    let mut ro = BTreeSet::new();
    let mut exec_paths = BTreeSet::new();

    if program.exists() {
        exec_paths.insert(program.to_path_buf());
        exec_paths.insert(program_canon.clone());
    }
    add_runtime_prefix(&mut ro, program, true, real_home, None);
    if program.exists() && !is_forbidden_prefix(program, real_home, None) {
        ro.insert(program.to_path_buf());
    }
    if program_canon.exists() && !is_forbidden_prefix(&program_canon, real_home, None) {
        ro.insert(program_canon.clone());
    }
    // macOS Framework Python binaries trampoline via `posix_spawn(..., POSIX_SPAWN_SETEXEC)`
    // into `Python.framework/Versions/.../Resources/Python.app/Contents/MacOS/Python`.
    for cand in [program, program_canon.as_path()] {
        if let Some(fw) = find_enclosing_python_framework(cand) {
            push_safe_ro(&mut ro, fw.clone(), real_home, None);
            exec_paths.insert(fw);
        }
    }

    let base_name = program
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("")
        .to_ascii_lowercase();
    let is_csharp_host = base_name == "dotnet"
        || program_canon
            .to_string_lossy()
            .replace('\\', "/")
            .to_ascii_lowercase()
            .contains("/obj/pdd-door/");

    if base_name == "java" {
        if let Some(java_home) = env::var_os("JAVA_HOME")
            .map(PathBuf::from)
            .filter(|p| p.is_absolute() && p.is_dir())
        {
            let jh = canonical_or_self(&java_home);
            push_safe_ro(&mut ro, jh.clone(), real_home, None);
            exec_paths.insert(jh);
        }
        for jvm_dir in [
            "/Library/Java/JavaVirtualMachines",
            "/opt/homebrew/opt/openjdk",
            "/opt/homebrew/Cellar",
            "/usr/lib/jvm",
        ] {
            let p = PathBuf::from(jvm_dir);
            if p.is_dir() {
                let c = canonical_or_self(&p);
                push_safe_ro(&mut ro, c.clone(), real_home, None);
                if jvm_dir != "/opt/homebrew/Cellar" {
                    exec_paths.insert(p);
                    exec_paths.insert(c);
                }
            }
        }
        if let Ok(entries) = fs::read_dir("/opt/homebrew/Cellar") {
            for entry in entries.flatten() {
                if entry
                    .file_name()
                    .to_str()
                    .is_some_and(|n| n.starts_with("openjdk"))
                {
                    let c = canonical_or_self(&entry.path());
                    push_safe_ro(&mut ro, c.clone(), real_home, None);
                    exec_paths.insert(c);
                }
            }
        }
    } else if is_csharp_host {
        if let Some(dotnet_root) = env::var_os("DOTNET_ROOT")
            .map(PathBuf::from)
            .filter(|p| p.is_absolute() && p.is_dir())
        {
            let dr = canonical_or_self(&dotnet_root);
            push_safe_ro(&mut ro, dr.clone(), real_home, None);
            exec_paths.insert(dr);
        }
        for d in [
            "/usr/share/dotnet",
            "/usr/local/share/dotnet",
            "/opt/homebrew/share/dotnet",
            "/etc/dotnet",
        ] {
            let p = PathBuf::from(d);
            if p.is_dir() {
                let c = canonical_or_self(&p);
                push_safe_ro(&mut ro, c.clone(), real_home, None);
                if d != "/etc/dotnet" {
                    exec_paths.insert(c);
                }
            }
        }
        if let Some(home) = real_home {
            let dot = home.join(".dotnet");
            if dot.is_dir() {
                let c = canonical_or_self(&dot);
                ro.insert(c.clone());
                exec_paths.insert(c);
            }
        }
    }

    // If the launcher is a shebang script (e.g. `#!/usr/bin/env python3`, `#!/usr/bin/python3`,
    // or a Volta/pyenv/asdf/mise shim), permit exec for its declared interpreter (and resolved
    // env target + framework) while still hard-denying process-fork and shells.
    if let Some(shebang) = parse_shebang_line(&program_canon) {
        let interp = PathBuf::from(&shebang[0]);
        if interp.is_absolute() && interp.exists() {
            let interp_canon = canonical_or_self(&interp);
            exec_paths.insert(interp.clone());
            exec_paths.insert(interp_canon.clone());
            add_runtime_prefix(&mut ro, &interp, true, real_home, None);
            for cand in [interp.as_path(), interp_canon.as_path()] {
                if let Some(fw) = find_enclosing_python_framework(cand) {
                    push_safe_ro(&mut ro, fw.clone(), real_home, None);
                    exec_paths.insert(fw);
                }
            }
            if interp.file_name().and_then(|s| s.to_str()) == Some("env") {
                if let Some(target_name) = shebang.iter().skip(1).find(|t| !t.starts_with('-')) {
                    let mut target_bins = Vec::new();
                    for sys_bin in ["/usr/local/bin", "/usr/bin", "/bin", "/opt/homebrew/bin"] {
                        let cand = Path::new(sys_bin).join(target_name);
                        if cand.is_file() {
                            target_bins.push(cand);
                        }
                    }
                    if let Some(found) = find_in_path_safe(target_name, None) {
                        target_bins.push(found);
                    }
                    for tb in target_bins {
                        let tb_c = canonical_or_self(&tb);
                        exec_paths.insert(tb.clone());
                        exec_paths.insert(tb_c.clone());
                        add_runtime_prefix(&mut ro, &tb, true, real_home, None);
                        for cand in [tb.as_path(), tb_c.as_path()] {
                            if let Some(fw) = find_enclosing_python_framework(cand) {
                                push_safe_ro(&mut ro, fw.clone(), real_home, None);
                                exec_paths.insert(fw);
                            }
                        }
                    }
                    #[cfg(target_os = "macos")]
                    if target_name.starts_with("python") {
                        let clt_py = PathBuf::from(
                            "/Library/Developer/CommandLineTools/Library/Frameworks/Python3.framework",
                        );
                        if clt_py.is_dir() {
                            push_safe_ro(&mut ro, clt_py.clone(), real_home, None);
                            exec_paths.insert(clt_py);
                        }
                        let clt_bin = PathBuf::from("/Library/Developer/CommandLineTools/usr/bin");
                        if clt_bin.is_dir() {
                            exec_paths.insert(clt_bin);
                        }
                    }
                }
            }
        }
        for p in &ro {
            if p.is_dir() {
                exec_paths.insert(p.clone());
            }
        }
    }

    // Exact single-file read-only grants (e.g. bundled `door-v2-js.mjs` / `door-v2-py.py`
    // even when installed under `~/.npm-global` or `~/.local/share/uv`).
    for file in extra_ro_files {
        if file.is_file() {
            ro.insert(file.clone());
            let canon = canonical_or_self(file);
            if canon.is_file() {
                ro.insert(canon);
            }
        }
    }

    BuilderReadLimit {
        copy_dir: worktree_canon,
        scratch_tmp: scratch_canon.clone(),
        extra_ro_paths: ro.into_iter().collect(),
        extra_rw_paths: Vec::new(),
        real_home: real_home.map(Path::to_path_buf),
        real_repo_root: None,
        writable_copy: false,
        network_policy: NetworkPolicy::DenyAll,
        process_spawn_policy: ProcessSpawnPolicy::DenyChildProcesses,
        allowed_exec_paths: exec_paths.into_iter().collect(),
        working_dir: Some(scratch_canon),
        codex_home: None,
        rustup_home: None,
        extra_env: Vec::new(),
    }
}

/// Resolve sandbox grants for executing a generated/verified code target during Story
/// verification (`PDD_JIT_VERIFY=1`) (P0-1):
/// - `copy_dir` is strictly READ-ONLY (`writable_copy: false`) so generated code cannot mutate
///   prompts, contracts, Stories, scenarios, `pdd.json`, or source files during Story execution.
/// - Only `scratch_tmp` is writable; live host repo, `$HOME`, ambient secrets, and Interpreter
///   tokens are completely unreachable.
/// - Network is `DenyAll` for CLI/MCP targets and `LoopbackTcpPort(port)` for managed HTTP targets.
pub fn resolve_verify_code_sandbox(
    copy_dir: &Path,
    scratch_tmp: &Path,
    program: &str,
    real_home: Option<&Path>,
    real_repo_root: Option<&Path>,
    network_policy: NetworkPolicy,
    extra_env: Vec<(String, String)>,
) -> BuilderReadLimit {
    let mut limit =
        resolve_build_sandbox(copy_dir, scratch_tmp, program, real_home, real_repo_root);
    limit.writable_copy = false;
    limit.extra_rw_paths.clear();
    limit.network_policy = network_policy;
    limit.extra_env.extend(extra_env);
    limit
}

/// Resolve sandbox grants for an explicitly authorized dependency-preparation phase
/// (`PDD_JIT_APPROVE_PACKAGES=1`) (P1-5):
/// - Preserves strict READ-ONLY `copy_dir` (`writable_copy: false`) so prompts, contracts,
///   Stories, scenarios, `pdd.json`, and source files remain kernel-enforced immutable.
/// - Grants write access only to `scratch_tmp` and empty/absent dependency and output
///   directories (`node_modules`, `.venv`, `venv`, `target`, `build`, `dist`, `.build`, `out`, `bin`).
/// - Removes offline-only env pins and enables HTTPS-only + DNS egress
///   (`NetworkPolicy::HostedInferenceHttpsOnly`) while still denying live repo access,
///   host `$HOME` secrets, ambient credentials, and arbitrary non-HTTPS network ports.
pub fn resolve_package_install_sandbox(
    copy_dir: &Path,
    scratch_tmp: &Path,
    program: &str,
    real_home: Option<&Path>,
    real_repo_root: Option<&Path>,
) -> BuilderReadLimit {
    let mut limit =
        resolve_build_sandbox(copy_dir, scratch_tmp, program, real_home, real_repo_root);
    let mut ro: BTreeSet<PathBuf> = limit.extra_ro_paths.into_iter().collect();
    for tool in [
        "pip", "pip3", "uv", "poetry", "python3", "python", "node", "npm", "pnpm", "yarn", "bun",
        "deno", "cargo", "go", "mvn", "gradle", "dotnet", "swift",
    ] {
        if let Some(found) = find_in_path_safe(tool, real_repo_root) {
            add_runtime_prefix(&mut ro, &found, true, real_home, real_repo_root);
        }
    }
    limit.extra_ro_paths = ro.into_iter().collect();

    let mut rw: BTreeSet<PathBuf> = limit.extra_rw_paths.into_iter().collect();
    for dep_dir in ["node_modules", ".venv", "venv"] {
        let candidate = limit.copy_dir.join(dep_dir);
        match fs::symlink_metadata(&candidate) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                if fs::create_dir(&candidate).is_ok() {
                    rw.insert(candidate);
                }
            }
            Ok(meta)
                if meta.is_dir()
                    && fs::read_dir(&candidate)
                        .ok()
                        .is_some_and(|mut it| it.next().is_none()) =>
            {
                rw.insert(candidate);
            }
            _ => {}
        }
    }
    limit.extra_rw_paths = rw.into_iter().collect();
    limit.extra_env.retain(|(k, _)| {
        !matches!(
            k.as_str(),
            "CARGO_NET_OFFLINE" | "npm_config_offline" | "GOPROXY"
        )
    });
    limit.network_policy = NetworkPolicy::HostedInferenceHttpsOnly;
    limit
}

/// Narrowed read-only Linux system runtime subdirectories (never `/usr` or `/usr/local` wholesale,
/// so live repositories under `/usr/local` stay unreachable).
const LINUX_USR_SUBDIRS: &[&str] = &[
    "/usr/bin",
    "/usr/sbin",
    "/usr/lib",
    "/usr/lib64",
    "/usr/lib32",
    "/usr/libexec",
    "/usr/share",
    "/usr/include",
    "/usr/local/bin",
    "/usr/local/sbin",
    "/usr/local/lib",
    "/usr/local/lib64",
    "/usr/local/libexec",
    "/usr/local/share",
    "/usr/local/include",
];

#[cfg(target_os = "linux")]
const LINUX_SYSTEM_RO_EXTRAS: &[&str] = &[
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
    "/etc/gai.conf",
    "/etc/nsswitch.conf",
    "/etc/passwd",
    "/etc/group",
    "/etc/localtime",
    "/etc/protocols",
    "/etc/services",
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

/// Narrowed read-only macOS system runtime subdirectories (never `/usr`, `/usr/local`,
/// or `/opt/homebrew` wholesale).
const MACOS_SYSTEM_RO_DIRS: &[&str] = &[
    "/System",
    "/usr/bin",
    "/usr/sbin",
    "/usr/lib",
    "/usr/libexec",
    "/usr/share",
    "/usr/include",
    "/usr/local/bin",
    "/usr/local/lib",
    "/usr/local/libexec",
    "/usr/local/share",
    "/usr/local/include",
    "/usr/local/Cellar",
    "/usr/local/opt",
    "/bin",
    "/sbin",
    "/opt/homebrew/bin",
    "/opt/homebrew/lib",
    "/opt/homebrew/libexec",
    "/opt/homebrew/share",
    "/opt/homebrew/include",
    "/opt/homebrew/Cellar",
    "/opt/homebrew/opt",
    "/opt/homebrew/Frameworks",
    "/Library/Developer/CommandLineTools",
    "/Library/Frameworks",
    "/Library/Java/JavaVirtualMachines",
    "/private/var/db/dyld",
    "/private/var/db/timezone",
    "/private/etc/ssl",
    "/private/etc/localtime",
    "/private/etc/protocols",
    "/private/etc/services",
    "/private/etc/passwd",
    "/private/etc/group",
    "/private/etc/paths",
    "/private/etc/paths.d",
];

#[cfg(unix)]
const TRUSTED_BWRAP_PATHS: &[&str] = &["/usr/bin/bwrap", "/bin/bwrap", "/usr/local/bin/bwrap"];

/// Verify a system executable is an absolute, root-owned, non-group/world-writable
/// file inside a standard system directory and never inside the repository.
#[cfg(unix)]
pub fn is_trusted_system_executable(path: &Path, real_repo_root: Option<&Path>) -> bool {
    use std::os::unix::fs::MetadataExt;
    if !path.is_absolute() {
        return false;
    }
    let Ok(canon) = fs::canonicalize(path) else {
        return false;
    };
    if is_path_inside_repo(&canon, real_repo_root) {
        return false;
    }
    let Some(parent) = canon.parent() else {
        return false;
    };
    if !matches!(
        parent.to_str(),
        Some("/usr/bin" | "/bin" | "/usr/sbin" | "/sbin" | "/usr/local/bin")
    ) {
        return false;
    }
    let Ok(meta) = fs::metadata(&canon) else {
        return false;
    };
    if !meta.is_file()
        || meta.uid() != 0
        || (meta.mode() & 0o022) != 0
        || (meta.mode() & 0o111) == 0
    {
        return false;
    }
    let Ok(pmeta) = fs::metadata(parent) else {
        return false;
    };
    pmeta.is_dir() && pmeta.uid() == 0 && (pmeta.mode() & 0o022) == 0
}

/// Resolve `bwrap` strictly from trusted root-owned absolute system paths, never from `PATH`.
#[cfg(unix)]
pub fn find_trusted_bwrap(real_repo_root: Option<&Path>) -> Option<PathBuf> {
    TRUSTED_BWRAP_PATHS
        .iter()
        .map(Path::new)
        .find(|p| is_trusted_system_executable(p, real_repo_root))
        .map(canonical_or_self)
}

/// Resolve `git` strictly from trusted absolute system locations (never from ambient `PATH`
/// or inside the repository) (P0-3).
pub fn trusted_git_bin(real_repo_root: Option<&Path>) -> io::Result<PathBuf> {
    #[cfg(unix)]
    {
        for candidate in ["/usr/bin/git", "/bin/git", "/usr/local/bin/git"] {
            let p = Path::new(candidate);
            if is_trusted_system_executable(p, real_repo_root) {
                return Ok(canonical_or_self(p));
            }
        }
        #[cfg(target_os = "macos")]
        {
            use std::os::unix::fs::MetadataExt;
            let hb = Path::new("/opt/homebrew/bin/git");
            if let Ok(canon) = fs::canonicalize(hb) {
                if !is_path_inside_repo(&canon, real_repo_root)
                    && canon.starts_with("/opt/homebrew/")
                {
                    if let (Ok(meta), Some(parent)) = (fs::metadata(&canon), canon.parent()) {
                        if let Ok(pmeta) = fs::metadata(parent) {
                            if meta.is_file()
                                && (meta.mode() & 0o022) == 0
                                && (meta.mode() & 0o111) != 0
                                && pmeta.is_dir()
                                && (pmeta.mode() & 0o022) == 0
                            {
                                return Ok(canon);
                            }
                        }
                    }
                }
            }
        }
        Err(io::Error::other(
            "trusted system git executable not found in standard system directories",
        ))
    }
    #[cfg(windows)]
    {
        for env_key in ["ProgramFiles", "ProgramFiles(x86)"] {
            if let Some(base) = env::var_os(env_key) {
                for rel in [r"Git\cmd\git.exe", r"Git\bin\git.exe"] {
                    let cand = PathBuf::from(&base).join(rel);
                    if cand.is_file() && !is_path_inside_repo(&cand, real_repo_root) {
                        return Ok(canonical_or_self(&cand));
                    }
                }
            }
        }
        Err(io::Error::other(
            "trusted system git.exe not found in Program Files",
        ))
    }
}

/// Build a hardened `git` command with cleared ambient environment, minimal safe PATH,
/// isolated scratch HOME/TMPDIR, and disabled hooks/fsmonitor/ext-protocol (P0-3).
pub fn safe_git_command(git: &Path, dir: &Path, scratch_home: Option<&Path>) -> Command {
    let mut cmd = Command::new(git);
    cmd.current_dir(dir).env_clear();
    #[cfg(unix)]
    cmd.env("PATH", "/usr/bin:/bin:/usr/local/bin");
    #[cfg(windows)]
    if let Some(sysroot) = env::var_os("SYSTEMROOT") {
        cmd.env("SYSTEMROOT", &sysroot);
        cmd.env("PATH", PathBuf::from(sysroot).join("System32"));
    }
    if let Some(home) = scratch_home {
        cmd.env("HOME", home)
            .env("TMPDIR", home)
            .env("TEMP", home)
            .env("TMP", home);
    }
    cmd.env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_ATTR_NOSYSTEM", "1")
        .env("GIT_TERMINAL_PROMPT", "0")
        .args([
            "-c",
            "core.fsmonitor=false",
            "-c",
            "core.hooksPath=/dev/null",
            "-c",
            "protocol.ext.allow=never",
            "-c",
            "core.sshCommand=/usr/bin/false",
        ]);
    cmd
}

fn sbpl_escape(path: &Path) -> String {
    path.to_string_lossy()
        .replace('\\', "\\\\")
        .replace('"', "\\\"")
}

/// Render the macOS Seatbelt profile restricting filesystem access to narrowed system
/// subdirs + throwaway copy and enforcing the configured network policy.
/// Verify that the live repository does not reside inside any required static system
/// read-only grant directory, failing closed instead of exposing the live repo (P1-2).
fn verify_no_static_grant_repo_overlap(limit: &BuilderReadLimit) -> io::Result<()> {
    let Some(repo) = limit.real_repo_root.as_deref() else {
        return Ok(());
    };
    let repo_c = canonical_or_self(repo);
    #[cfg(target_os = "macos")]
    let static_dirs: &[&str] = MACOS_SYSTEM_RO_DIRS;
    #[cfg(not(target_os = "macos"))]
    let static_dirs: &[&str] = LINUX_USR_SUBDIRS;
    for dir in static_dirs {
        let p = Path::new(dir);
        if repo_c == p || repo_c.starts_with(p) {
            return Err(io::Error::other(format!(
                "sandbox isolation unavailable: live repository overlaps static system grant ({dir})"
            )));
        }
    }
    #[cfg(not(target_os = "macos"))]
    for dir in LINUX_SYSTEM_ETC_RO
        .iter()
        .chain(["/bin", "/sbin", "/lib", "/lib64", "/lib32"].iter())
    {
        let p = Path::new(dir);
        if repo_c == p || repo_c.starts_with(p) {
            return Err(io::Error::other(format!(
                "sandbox isolation unavailable: live repository overlaps static system grant ({dir})"
            )));
        }
    }
    Ok(())
}

pub fn render_builder_seatbelt_profile(limit: &BuilderReadLimit) -> String {
    let mut sb = String::new();
    sb.push_str("(version 1)\n");
    sb.push_str("(deny default)\n");
    sb.push_str("(deny network-inbound)\n");
    match limit.network_policy {
        NetworkPolicy::DenyAll => {
            sb.push_str("(deny network-outbound)\n");
            sb.push_str("(deny network-bind)\n");
        }
        NetworkPolicy::HostedInferenceHttpsOnly => {
            sb.push_str("(deny network-outbound)\n");
            sb.push_str("(allow network-outbound (remote tcp \"*:443\"))\n");
            sb.push_str("(allow network-outbound (remote udp \"*:53\"))\n");
            sb.push_str("(allow network-outbound (remote tcp \"*:53\"))\n");
        }
        NetworkPolicy::LoopbackTcpPort(port) => {
            sb.push_str("(deny network-outbound)\n");
            sb.push_str(&format!(
                "(allow network-bind (local tcp \"127.0.0.1:{port}\") (local tcp \"localhost:{port}\"))\n"
            ));
            sb.push_str(&format!(
                "(allow network-inbound (local tcp \"127.0.0.1:{port}\") (local tcp \"localhost:{port}\"))\n"
            ));
            sb.push_str(&format!(
                "(allow network-outbound (remote tcp \"127.0.0.1:{port}\") (remote tcp \"localhost:{port}\"))\n"
            ));
        }
    }
    match limit.process_spawn_policy {
        ProcessSpawnPolicy::Allow => {
            sb.push_str("(allow process-fork)\n");
            sb.push_str("(allow process-exec)\n");
            sb.push_str("(allow mach-lookup)\n");
        }
        ProcessSpawnPolicy::DenyChildProcesses => {
            sb.push_str("(deny process-fork)\n");
            if !limit.allowed_exec_paths.is_empty() {
                sb.push_str("(allow process-exec\n");
                for path in &limit.allowed_exec_paths {
                    if path.is_dir() {
                        sb.push_str(&format!("  (subpath \"{}\")\n", sbpl_escape(path)));
                    } else {
                        sb.push_str(&format!("  (literal \"{}\")\n", sbpl_escape(path)));
                    }
                }
                sb.push_str(")\n");
            }
            let denied_bins: Vec<&str> = [
                "/bin/sh",
                "/bin/bash",
                "/bin/zsh",
                "/usr/bin/open",
                "/bin/launchctl",
                "/usr/bin/osascript",
                "/usr/bin/security",
                "/usr/bin/ssh",
                "/usr/bin/curl",
                "/usr/bin/nc",
            ]
            .into_iter()
            .filter(|b| !limit.allowed_exec_paths.iter().any(|p| p == Path::new(b)))
            .collect();
            if !denied_bins.is_empty() {
                sb.push_str("(deny process-exec\n");
                for b in denied_bins {
                    sb.push_str(&format!("  (literal \"{b}\")\n"));
                }
                sb.push_str(")\n");
            }
            sb.push_str("(allow mach-lookup (global-name \"com.apple.system.logger\"))\n");
        }
    }
    sb.push_str("(allow file-map-executable)\n");
    sb.push_str("(allow process-info* (target same-sandbox))\n");
    sb.push_str("(allow signal (target same-sandbox))\n");
    sb.push_str("(allow sysctl-read)\n");
    sb.push_str("(allow file-read-metadata)\n");
    sb.push_str("(allow file-ioctl (literal \"/dev/null\") (literal \"/dev/tty\"))\n");

    sb.push_str("(allow file-read*\n");
    sb.push_str("  (literal \"/\")\n");
    for sys_dir in MACOS_SYSTEM_RO_DIRS {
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

    sb.push_str("(allow file-read* file-write*\n");
    if limit.writable_copy {
        sb.push_str(&format!(
            "  (subpath \"{}\")\n",
            sbpl_escape(&limit.copy_dir)
        ));
    }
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

/// Build Linux Bubblewrap (`bwrap`) fallback arguments with narrowed system subdirs
/// and `--unshare-net` whenever `NetworkPolicy::DenyAll` is requested.
pub fn build_bwrap_read_limit_args(
    limit: &BuilderReadLimit,
    program: &str,
    program_args: &[String],
) -> Vec<String> {
    debug_assert_eq!(
        limit.network_policy,
        NetworkPolicy::DenyAll,
        "bwrap backend only supports DenyAll network isolation"
    );
    let mut args = vec![
        "--unshare-user".to_string(),
        "--unshare-pid".to_string(),
        "--unshare-ipc".to_string(),
        "--unshare-net".to_string(),
    ];
    args.extend([
        "--die-with-parent".to_string(),
        "--new-session".to_string(),
        "--dir".to_string(),
        "/usr".to_string(),
        "--dir".to_string(),
        "/usr/local".to_string(),
    ]);
    for sys in LINUX_USR_SUBDIRS {
        let p = Path::new(sys);
        if p.exists() {
            args.extend(["--ro-bind".to_string(), sys.to_string(), sys.to_string()]);
        }
    }
    for sys in ["/bin", "/sbin", "/lib", "/lib64", "/lib32"] {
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
    let copy_bind = if limit.writable_copy {
        "--bind"
    } else {
        "--ro-bind"
    };
    args.extend([
        "--dev".to_string(),
        "/dev".to_string(),
        "--proc".to_string(),
        "/proc".to_string(),
        "--tmpfs".to_string(),
        "/tmp".to_string(),
        "--tmpfs".to_string(),
        "/home".to_string(),
        copy_bind.to_string(),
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
    // Remount `/tmp` and `/home` read-only AFTER creating child bind mountpoints
    // (`copy_dir`, `scratch_tmp`, `extra_*`) inside them so `bwrap` can mkdir the
    // mountpoints while leaving `/tmp` itself non-writable outside `scratch_tmp`.
    if limit.process_spawn_policy == ProcessSpawnPolicy::DenyChildProcesses {
        args.extend(["--remount-ro".to_string(), "/tmp".to_string()]);
        args.extend(["--remount-ro".to_string(), "/home".to_string()]);
    }
    let chdir = limit
        .working_dir
        .as_deref()
        .unwrap_or(limit.copy_dir.as_path());
    args.extend([
        "--chdir".to_string(),
        chdir.to_string_lossy().into_owned(),
        "--".to_string(),
        program.to_string(),
    ]);
    args.extend(program_args.iter().cloned());
    args
}

/// Minimum Landlock ABI version required for fail-closed filesystem truncation control
/// (ABI >= 3 adds `LANDLOCK_ACCESS_FS_TRUNCATE`) and TCP network restriction
/// (ABI >= 4 adds `handled_access_net`).
pub const MIN_LANDLOCK_ABI: u32 = 4;

#[cfg(any(target_os = "linux", test))]
#[derive(Debug, Clone, PartialEq, Eq)]
enum LinuxSandboxBackend {
    Landlock(u32),
    Bwrap(PathBuf),
}

#[cfg(target_os = "linux")]
fn linux_seccomp_supported() -> bool {
    cfg!(any(target_arch = "x86_64", target_arch = "aarch64"))
}

#[cfg(any(target_os = "linux", test))]
fn select_linux_backend(
    abi: Option<u32>,
    seccomp_supported: bool,
    trusted_bwrap: Option<PathBuf>,
    policy: NetworkPolicy,
) -> io::Result<LinuxSandboxBackend> {
    if seccomp_supported {
        if let Some(v) = abi.filter(|&v| v >= MIN_LANDLOCK_ABI) {
            return Ok(LinuxSandboxBackend::Landlock(v));
        }
    }
    match policy {
        NetworkPolicy::DenyAll => {
            if let Some(bwrap) = trusted_bwrap {
                Ok(LinuxSandboxBackend::Bwrap(bwrap))
            } else {
                Err(io::Error::other(
                    "builder sandbox isolation unavailable (requires Landlock ABI >= 4 with seccomp-BPF or trusted bwrap --unshare-net)",
                ))
            }
        }
        NetworkPolicy::HostedInferenceHttpsOnly => Err(io::Error::other(
            "hosted inference HTTPS-only isolation requires Landlock ABI >= 4 with seccomp-BPF on Linux",
        )),
        NetworkPolicy::LoopbackTcpPort(_) => Err(io::Error::other(
            "loopback-only verification sandbox requires Landlock ABI >= 4 with seccomp-BPF on Linux",
        )),
    }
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
    const LANDLOCK_RULE_NET_PORT: u32 = 2;

    const FS_EXECUTE: u64 = 1 << 0;
    const FS_WRITE_FILE: u64 = 1 << 1;
    const FS_READ_FILE: u64 = 1 << 2;
    const FS_READ_DIR: u64 = 1 << 3;
    const FS_V1_ALL: u64 = (1 << 13) - 1;
    const FS_REFER: u64 = 1 << 13;
    const FS_TRUNCATE: u64 = 1 << 14;

    const NET_BIND_TCP: u64 = 1 << 0;
    const NET_CONNECT_TCP: u64 = 1 << 1;
    const SCOPE_ABSTRACT_UNIX_SOCKET: u64 = 1 << 0;
    const SCOPE_SIGNAL: u64 = 1 << 1;

    #[repr(C)]
    pub(super) struct LandlockRulesetAttr {
        handled_access_fs: u64,
        handled_access_net: u64,
    }

    #[repr(C)]
    pub(super) struct LandlockRulesetAttrV6 {
        handled_access_fs: u64,
        handled_access_net: u64,
        scoped: u64,
    }

    #[repr(C, packed)]
    pub(super) struct LandlockPathBeneathAttr {
        allowed_access: u64,
        parent_fd: i32,
    }

    #[repr(C)]
    pub(super) struct LandlockNetPortAttr {
        allowed_access: u64,
        port: u64,
    }

    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    pub(super) mod seccomp_net {
        use std::io;

        #[repr(C)]
        pub(super) struct SockFilter {
            code: u16,
            jt: u8,
            jf: u8,
            k: u32,
        }

        #[repr(C)]
        struct SockFprog {
            len: u16,
            filter: *const SockFilter,
        }

        const BPF_LD: u16 = 0x00;
        const BPF_W: u16 = 0x00;
        const BPF_ABS: u16 = 0x20;
        const BPF_ALU: u16 = 0x04;
        const BPF_AND: u16 = 0x50;
        const BPF_JMP: u16 = 0x05;
        const BPF_JEQ: u16 = 0x10;
        const BPF_K: u16 = 0x00;
        const BPF_RET: u16 = 0x06;

        const SECCOMP_RET_ERRNO: u32 = 0x0005_0000;
        const SECCOMP_RET_ALLOW: u32 = 0x7fff_0000;

        #[cfg(target_arch = "x86_64")]
        const AUDIT_ARCH: u32 = 0xc000_003e;
        #[cfg(target_arch = "aarch64")]
        const AUDIT_ARCH: u32 = 0xc000_00b7;

        const SYS_SOCKET: u32 = libc::SYS_socket as u32;
        const SYS_SETSID: u32 = libc::SYS_setsid as u32;
        const SYS_SETPGID: u32 = libc::SYS_setpgid as u32;
        const SYS_CLONE: u32 = libc::SYS_clone as u32;
        const SYS_CLONE3: u32 = 435;
        #[cfg(target_arch = "x86_64")]
        const SYS_FORK: u32 = libc::SYS_fork as u32;
        #[cfg(target_arch = "x86_64")]
        const SYS_VFORK: u32 = libc::SYS_vfork as u32;
        const CLONE_THREAD: u32 = 0x0001_0000;
        const AF_INET: u32 = libc::AF_INET as u32;
        const AF_INET6: u32 = libc::AF_INET6 as u32;
        const SOCK_STREAM: u32 = libc::SOCK_STREAM as u32;

        /// Build a seccomp-BPF filter that denies all `SYS_socket` calls (`EACCES`),
        /// denies `setsid`/`setpgid` (`EPERM`), returns `ENOSYS` for `clone3` (so glibc
        /// `pthread_create` falls back cleanly to `clone(CLONE_THREAD)` while raw `clone3`
        /// never creates child processes), denies `fork`/`vfork` (`EPERM`), and denies any
        /// `clone` call lacking `CLONE_THREAD` (`EPERM`).
        pub(super) fn build_deny_all_sockets_and_spawn_filter() -> Vec<SockFilter> {
            let deny_eacces = SECCOMP_RET_ERRNO | (libc::EACCES as u32 & 0x0000_ffff);
            let deny_eperm = SECCOMP_RET_ERRNO | (libc::EPERM as u32 & 0x0000_ffff);
            let deny_enosys = SECCOMP_RET_ERRNO | (libc::ENOSYS as u32 & 0x0000_ffff);
            #[cfg(target_arch = "x86_64")]
            {
                vec![
                    // 0: load arch
                    SockFilter {
                        code: BPF_LD | BPF_W | BPF_ABS,
                        jt: 0,
                        jf: 0,
                        k: 4,
                    },
                    // 1: arch == AUDIT_ARCH ? goto 3 : goto 2
                    SockFilter {
                        code: BPF_JMP | BPF_JEQ | BPF_K,
                        jt: 1,
                        jf: 0,
                        k: AUDIT_ARCH,
                    },
                    // 2: wrong arch -> EPERM
                    SockFilter {
                        code: BPF_RET | BPF_K,
                        jt: 0,
                        jf: 0,
                        k: deny_eperm,
                    },
                    // 3: load syscall nr
                    SockFilter {
                        code: BPF_LD | BPF_W | BPF_ABS,
                        jt: 0,
                        jf: 0,
                        k: 0,
                    },
                    // 4: nr == SYS_SOCKET ? goto 16 (EACCES) : goto 5
                    SockFilter {
                        code: BPF_JMP | BPF_JEQ | BPF_K,
                        jt: 11,
                        jf: 0,
                        k: SYS_SOCKET,
                    },
                    // 5: nr == SYS_CLONE3 ? goto 15 (ENOSYS) : goto 6
                    SockFilter {
                        code: BPF_JMP | BPF_JEQ | BPF_K,
                        jt: 9,
                        jf: 0,
                        k: SYS_CLONE3,
                    },
                    // 6: nr == SYS_SETSID ? goto 14 (EPERM) : goto 7
                    SockFilter {
                        code: BPF_JMP | BPF_JEQ | BPF_K,
                        jt: 7,
                        jf: 0,
                        k: SYS_SETSID,
                    },
                    // 7: nr == SYS_SETPGID ? goto 14 (EPERM) : goto 8
                    SockFilter {
                        code: BPF_JMP | BPF_JEQ | BPF_K,
                        jt: 6,
                        jf: 0,
                        k: SYS_SETPGID,
                    },
                    // 8: nr == SYS_FORK ? goto 14 (EPERM) : goto 9
                    SockFilter {
                        code: BPF_JMP | BPF_JEQ | BPF_K,
                        jt: 5,
                        jf: 0,
                        k: SYS_FORK,
                    },
                    // 9: nr == SYS_VFORK ? goto 14 (EPERM) : goto 10
                    SockFilter {
                        code: BPF_JMP | BPF_JEQ | BPF_K,
                        jt: 4,
                        jf: 0,
                        k: SYS_VFORK,
                    },
                    // 10: nr == SYS_CLONE ? goto 11 : goto 17 (ALLOW)
                    SockFilter {
                        code: BPF_JMP | BPF_JEQ | BPF_K,
                        jt: 0,
                        jf: 6,
                        k: SYS_CLONE,
                    },
                    // 11: load clone flags (args[0] low 32 bits)
                    SockFilter {
                        code: BPF_LD | BPF_W | BPF_ABS,
                        jt: 0,
                        jf: 0,
                        k: 16,
                    },
                    // 12: flags & CLONE_THREAD
                    SockFilter {
                        code: BPF_ALU | BPF_AND | BPF_K,
                        jt: 0,
                        jf: 0,
                        k: CLONE_THREAD,
                    },
                    // 13: (flags & CLONE_THREAD) == 0 ? goto 14 (EPERM) : goto 17 (ALLOW)
                    SockFilter {
                        code: BPF_JMP | BPF_JEQ | BPF_K,
                        jt: 0,
                        jf: 3,
                        k: 0,
                    },
                    // 14: EPERM
                    SockFilter {
                        code: BPF_RET | BPF_K,
                        jt: 0,
                        jf: 0,
                        k: deny_eperm,
                    },
                    // 15: ENOSYS
                    SockFilter {
                        code: BPF_RET | BPF_K,
                        jt: 0,
                        jf: 0,
                        k: deny_enosys,
                    },
                    // 16: EACCES
                    SockFilter {
                        code: BPF_RET | BPF_K,
                        jt: 0,
                        jf: 0,
                        k: deny_eacces,
                    },
                    // 17: ALLOW
                    SockFilter {
                        code: BPF_RET | BPF_K,
                        jt: 0,
                        jf: 0,
                        k: SECCOMP_RET_ALLOW,
                    },
                ]
            }
            #[cfg(target_arch = "aarch64")]
            {
                vec![
                    // 0: load arch
                    SockFilter {
                        code: BPF_LD | BPF_W | BPF_ABS,
                        jt: 0,
                        jf: 0,
                        k: 4,
                    },
                    // 1: arch == AUDIT_ARCH ? goto 3 : goto 2
                    SockFilter {
                        code: BPF_JMP | BPF_JEQ | BPF_K,
                        jt: 1,
                        jf: 0,
                        k: AUDIT_ARCH,
                    },
                    // 2: wrong arch -> EPERM
                    SockFilter {
                        code: BPF_RET | BPF_K,
                        jt: 0,
                        jf: 0,
                        k: deny_eperm,
                    },
                    // 3: load syscall nr
                    SockFilter {
                        code: BPF_LD | BPF_W | BPF_ABS,
                        jt: 0,
                        jf: 0,
                        k: 0,
                    },
                    // 4: nr == SYS_SOCKET ? goto 14 (EACCES) : goto 5
                    SockFilter {
                        code: BPF_JMP | BPF_JEQ | BPF_K,
                        jt: 9,
                        jf: 0,
                        k: SYS_SOCKET,
                    },
                    // 5: nr == SYS_CLONE3 ? goto 13 (ENOSYS) : goto 6
                    SockFilter {
                        code: BPF_JMP | BPF_JEQ | BPF_K,
                        jt: 7,
                        jf: 0,
                        k: SYS_CLONE3,
                    },
                    // 6: nr == SYS_SETSID ? goto 12 (EPERM) : goto 7
                    SockFilter {
                        code: BPF_JMP | BPF_JEQ | BPF_K,
                        jt: 5,
                        jf: 0,
                        k: SYS_SETSID,
                    },
                    // 7: nr == SYS_SETPGID ? goto 12 (EPERM) : goto 8
                    SockFilter {
                        code: BPF_JMP | BPF_JEQ | BPF_K,
                        jt: 4,
                        jf: 0,
                        k: SYS_SETPGID,
                    },
                    // 8: nr == SYS_CLONE ? goto 9 : goto 15 (ALLOW)
                    SockFilter {
                        code: BPF_JMP | BPF_JEQ | BPF_K,
                        jt: 0,
                        jf: 6,
                        k: SYS_CLONE,
                    },
                    // 9: load clone flags (args[0] low 32 bits)
                    SockFilter {
                        code: BPF_LD | BPF_W | BPF_ABS,
                        jt: 0,
                        jf: 0,
                        k: 16,
                    },
                    // 10: flags & CLONE_THREAD
                    SockFilter {
                        code: BPF_ALU | BPF_AND | BPF_K,
                        jt: 0,
                        jf: 0,
                        k: CLONE_THREAD,
                    },
                    // 11: (flags & CLONE_THREAD) == 0 ? goto 12 (EPERM) : goto 15 (ALLOW)
                    SockFilter {
                        code: BPF_JMP | BPF_JEQ | BPF_K,
                        jt: 0,
                        jf: 3,
                        k: 0,
                    },
                    // 12: EPERM
                    SockFilter {
                        code: BPF_RET | BPF_K,
                        jt: 0,
                        jf: 0,
                        k: deny_eperm,
                    },
                    // 13: ENOSYS
                    SockFilter {
                        code: BPF_RET | BPF_K,
                        jt: 0,
                        jf: 0,
                        k: deny_enosys,
                    },
                    // 14: EACCES
                    SockFilter {
                        code: BPF_RET | BPF_K,
                        jt: 0,
                        jf: 0,
                        k: deny_eacces,
                    },
                    // 15: ALLOW
                    SockFilter {
                        code: BPF_RET | BPF_K,
                        jt: 0,
                        jf: 0,
                        k: SECCOMP_RET_ALLOW,
                    },
                ]
            }
        }

        pub(in super::super) fn serialize_deny_all_sockets_and_spawn_filter() -> Vec<u8> {
            let filter = build_deny_all_sockets_and_spawn_filter();
            let byte_len = filter.len() * std::mem::size_of::<SockFilter>();
            let mut out = Vec::with_capacity(byte_len);
            for insn in &filter {
                out.extend_from_slice(&insn.code.to_ne_bytes());
                out.push(insn.jt);
                out.push(insn.jf);
                out.extend_from_slice(&insn.k.to_ne_bytes());
            }
            out
        }

        pub(super) unsafe fn install_deny_all_sockets_and_spawn(
            filter: &[SockFilter],
        ) -> io::Result<()> {
            let prog = SockFprog {
                len: filter.len() as u16,
                filter: filter.as_ptr(),
            };
            let rc = libc::prctl(
                libc::PR_SET_SECCOMP,
                libc::SECCOMP_MODE_FILTER,
                &prog as *const SockFprog,
            );
            if rc != 0 {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        }

        /// For `DenyAll`, block ALL `SYS_SOCKET` domains (IP, Unix-domain, Netlink, Packet,
        /// Vsock, etc.) so host-local IPC services are unreachable (internal `socketpair`
        /// remains available for language runtimes), AND block `SYS_SETSID`/`SYS_SETPGID`
        /// so descendants cannot escape their process group (P1-3, P1-4).
        pub(super) unsafe fn install_deny_all_sockets() -> io::Result<()> {
            let deny_eacces = SECCOMP_RET_ERRNO | (libc::EACCES as u32 & 0x0000_ffff);
            let deny_eperm = SECCOMP_RET_ERRNO | (libc::EPERM as u32 & 0x0000_ffff);
            let filter: [SockFilter; 10] = [
                // 0: load arch
                SockFilter {
                    code: BPF_LD | BPF_W | BPF_ABS,
                    jt: 0,
                    jf: 0,
                    k: 4,
                },
                // 1: arch == AUDIT_ARCH ? goto 3 : goto 2
                SockFilter {
                    code: BPF_JMP | BPF_JEQ | BPF_K,
                    jt: 1,
                    jf: 0,
                    k: AUDIT_ARCH,
                },
                // 2: wrong arch -> EPERM
                SockFilter {
                    code: BPF_RET | BPF_K,
                    jt: 0,
                    jf: 0,
                    k: deny_eperm,
                },
                // 3: load syscall nr
                SockFilter {
                    code: BPF_LD | BPF_W | BPF_ABS,
                    jt: 0,
                    jf: 0,
                    k: 0,
                },
                // 4: nr == SYS_SOCKET ? goto 8 (EACCES) : goto 5
                SockFilter {
                    code: BPF_JMP | BPF_JEQ | BPF_K,
                    jt: 3,
                    jf: 0,
                    k: SYS_SOCKET,
                },
                // 5: nr == SYS_SETSID ? goto 7 (EPERM) : goto 6
                SockFilter {
                    code: BPF_JMP | BPF_JEQ | BPF_K,
                    jt: 1,
                    jf: 0,
                    k: SYS_SETSID,
                },
                // 6: nr == SYS_SETPGID ? goto 7 (EPERM) : goto 9 (ALLOW)
                SockFilter {
                    code: BPF_JMP | BPF_JEQ | BPF_K,
                    jt: 0,
                    jf: 2,
                    k: SYS_SETPGID,
                },
                // 7: EPERM
                SockFilter {
                    code: BPF_RET | BPF_K,
                    jt: 0,
                    jf: 0,
                    k: deny_eperm,
                },
                // 8: EACCES
                SockFilter {
                    code: BPF_RET | BPF_K,
                    jt: 0,
                    jf: 0,
                    k: deny_eacces,
                },
                // 9: ALLOW
                SockFilter {
                    code: BPF_RET | BPF_K,
                    jt: 0,
                    jf: 0,
                    k: SECCOMP_RET_ALLOW,
                },
            ];
            let prog = SockFprog {
                len: filter.len() as u16,
                filter: filter.as_ptr(),
            };
            let rc = libc::prctl(
                libc::PR_SET_SECCOMP,
                libc::SECCOMP_MODE_FILTER,
                &prog as *const SockFprog,
            );
            if rc != 0 {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        }

        /// For `HostedInferenceHttpsOnly`, allow ONLY `AF_INET`/`AF_INET6` with `SOCK_STREAM`
        /// (restricted in-kernel to TCP ports 443 and 53 by Landlock ABI v4+; DNS uses TCP
        /// port 53 via `RES_OPTIONS=use-vc`). Denies `AF_UNIX`, `AF_NETLINK`, `SOCK_DGRAM`,
        /// `SOCK_RAW`, all other socket domains, and `SYS_SETSID`/`SYS_SETPGID` (P1-3, P1-4).
        pub(super) unsafe fn install_hosted_inference_socket_filter() -> io::Result<()> {
            let deny_eacces = SECCOMP_RET_ERRNO | (libc::EACCES as u32 & 0x0000_ffff);
            let deny_eperm = SECCOMP_RET_ERRNO | (libc::EPERM as u32 & 0x0000_ffff);
            let filter: [SockFilter; 16] = [
                // 0: load arch
                SockFilter {
                    code: BPF_LD | BPF_W | BPF_ABS,
                    jt: 0,
                    jf: 0,
                    k: 4,
                },
                // 1: arch == AUDIT_ARCH ? goto 3 : goto 2
                SockFilter {
                    code: BPF_JMP | BPF_JEQ | BPF_K,
                    jt: 1,
                    jf: 0,
                    k: AUDIT_ARCH,
                },
                // 2: wrong arch -> EPERM
                SockFilter {
                    code: BPF_RET | BPF_K,
                    jt: 0,
                    jf: 0,
                    k: deny_eperm,
                },
                // 3: load nr
                SockFilter {
                    code: BPF_LD | BPF_W | BPF_ABS,
                    jt: 0,
                    jf: 0,
                    k: 0,
                },
                // 4: nr == SYS_SETSID ? goto 13 (EPERM) : goto 5
                SockFilter {
                    code: BPF_JMP | BPF_JEQ | BPF_K,
                    jt: 8,
                    jf: 0,
                    k: SYS_SETSID,
                },
                // 5: nr == SYS_SETPGID ? goto 13 (EPERM) : goto 6
                SockFilter {
                    code: BPF_JMP | BPF_JEQ | BPF_K,
                    jt: 7,
                    jf: 0,
                    k: SYS_SETPGID,
                },
                // 6: nr == SYS_SOCKET ? goto 7 : goto 15 (ALLOW)
                SockFilter {
                    code: BPF_JMP | BPF_JEQ | BPF_K,
                    jt: 0,
                    jf: 8,
                    k: SYS_SOCKET,
                },
                // 7: load socket domain (args[0])
                SockFilter {
                    code: BPF_LD | BPF_W | BPF_ABS,
                    jt: 0,
                    jf: 0,
                    k: 16,
                },
                // 8: domain == AF_INET ? goto 10 : goto 9
                SockFilter {
                    code: BPF_JMP | BPF_JEQ | BPF_K,
                    jt: 1,
                    jf: 0,
                    k: AF_INET,
                },
                // 9: domain == AF_INET6 ? goto 10 : goto 14 (EACCES)
                SockFilter {
                    code: BPF_JMP | BPF_JEQ | BPF_K,
                    jt: 0,
                    jf: 4,
                    k: AF_INET6,
                },
                // 10: load socket type (args[1])
                SockFilter {
                    code: BPF_LD | BPF_W | BPF_ABS,
                    jt: 0,
                    jf: 0,
                    k: 24,
                },
                // 11: mask off SOCK_NONBLOCK/SOCK_CLOEXEC
                SockFilter {
                    code: BPF_ALU | BPF_AND | BPF_K,
                    jt: 0,
                    jf: 0,
                    k: 0xF,
                },
                // 12: type == SOCK_STREAM ? goto 15 (ALLOW) : goto 14 (EACCES)
                SockFilter {
                    code: BPF_JMP | BPF_JEQ | BPF_K,
                    jt: 2,
                    jf: 1,
                    k: SOCK_STREAM,
                },
                // 13: EPERM
                SockFilter {
                    code: BPF_RET | BPF_K,
                    jt: 0,
                    jf: 0,
                    k: deny_eperm,
                },
                // 14: EACCES
                SockFilter {
                    code: BPF_RET | BPF_K,
                    jt: 0,
                    jf: 0,
                    k: deny_eacces,
                },
                // 15: ALLOW
                SockFilter {
                    code: BPF_RET | BPF_K,
                    jt: 0,
                    jf: 0,
                    k: SECCOMP_RET_ALLOW,
                },
            ];
            let prog = SockFprog {
                len: filter.len() as u16,
                filter: filter.as_ptr(),
            };
            let rc = libc::prctl(
                libc::PR_SET_SECCOMP,
                libc::SECCOMP_MODE_FILTER,
                &prog as *const SockFprog,
            );
            if rc != 0 {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        }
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
        for p in LINUX_USR_SUBDIRS {
            push(Path::new(p), false);
        }
        for p in LINUX_SYSTEM_RO_EXTRAS {
            push(Path::new(p), false);
        }
        for p in LINUX_SYSTEM_ETC_RO {
            push(Path::new(p), false);
        }
        for p in LINUX_SYSTEM_RW_DEVS {
            push(Path::new(p), true);
        }
        push(&limit.copy_dir, limit.writable_copy);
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
        if abi < MIN_LANDLOCK_ABI {
            return Err(io::Error::other(format!(
                "Landlock ABI {abi} is below required minimum {MIN_LANDLOCK_ABI}"
            )));
        }
        let rules = collect_rules(limit)?;
        let net_policy = limit.network_policy;
        let spawn_policy = limit.process_spawn_policy;
        #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
        let deny_spawn_filter = if net_policy == NetworkPolicy::DenyAll
            && spawn_policy == ProcessSpawnPolicy::DenyChildProcesses
        {
            Some(seccomp_net::build_deny_all_sockets_and_spawn_filter())
        } else {
            None
        };
        let handled_fs = FS_V1_ALL | FS_REFER | FS_TRUNCATE;
        let handled_net = NET_BIND_TCP | NET_CONNECT_TCP;
        let ro_dir = FS_EXECUTE | FS_READ_FILE | FS_READ_DIR;
        let ro_file = FS_EXECUTE | FS_READ_FILE;
        let rw_dir = handled_fs;
        let rw_file = FS_EXECUTE | FS_READ_FILE | FS_WRITE_FILE | FS_TRUNCATE;

        // SAFETY: closure uses only async-signal-safe syscalls on pre-allocated buffers.
        unsafe {
            cmd.pre_exec(move || {
                if libc::prctl(libc::PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0 {
                    return Err(io::Error::last_os_error());
                }
                let rfd = if abi >= 6 {
                    let attr = LandlockRulesetAttrV6 {
                        handled_access_fs: handled_fs,
                        handled_access_net: handled_net,
                        scoped: SCOPE_ABSTRACT_UNIX_SOCKET | SCOPE_SIGNAL,
                    };
                    libc::syscall(
                        SYS_LANDLOCK_CREATE_RULESET,
                        &attr as *const LandlockRulesetAttrV6,
                        std::mem::size_of::<LandlockRulesetAttrV6>(),
                        0 as libc::c_ulong,
                    )
                } else {
                    let attr = LandlockRulesetAttr {
                        handled_access_fs: handled_fs,
                        handled_access_net: handled_net,
                    };
                    libc::syscall(
                        SYS_LANDLOCK_CREATE_RULESET,
                        &attr as *const LandlockRulesetAttr,
                        std::mem::size_of::<LandlockRulesetAttr>(),
                        0 as libc::c_ulong,
                    )
                };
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
                match net_policy {
                    NetworkPolicy::HostedInferenceHttpsOnly => {
                        for port in [443u64, 53u64] {
                            let net_rule = LandlockNetPortAttr {
                                allowed_access: NET_CONNECT_TCP,
                                port,
                            };
                            let rc = libc::syscall(
                                SYS_LANDLOCK_ADD_RULE,
                                rfd as libc::c_long,
                                LANDLOCK_RULE_NET_PORT as libc::c_ulong,
                                &net_rule as *const LandlockNetPortAttr,
                                0 as libc::c_ulong,
                            );
                            if rc != 0 {
                                let err = io::Error::last_os_error();
                                libc::close(rfd);
                                return Err(err);
                            }
                        }
                    }
                    NetworkPolicy::LoopbackTcpPort(port) => {
                        let net_rule = LandlockNetPortAttr {
                            allowed_access: NET_BIND_TCP | NET_CONNECT_TCP,
                            port: u64::from(port),
                        };
                        let rc = libc::syscall(
                            SYS_LANDLOCK_ADD_RULE,
                            rfd as libc::c_long,
                            LANDLOCK_RULE_NET_PORT as libc::c_ulong,
                            &net_rule as *const LandlockNetPortAttr,
                            0 as libc::c_ulong,
                        );
                        if rc != 0 {
                            let err = io::Error::last_os_error();
                            libc::close(rfd);
                            return Err(err);
                        }
                    }
                    NetworkPolicy::DenyAll => {}
                }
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
                #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
                match (net_policy, spawn_policy) {
                    (NetworkPolicy::DenyAll, ProcessSpawnPolicy::DenyChildProcesses) => {
                        if let Some(filter) = deny_spawn_filter.as_deref() {
                            seccomp_net::install_deny_all_sockets_and_spawn(filter)?;
                        } else {
                            return Err(io::Error::other(
                                "seccomp door filter unexpectedly absent",
                            ));
                        }
                    }
                    (NetworkPolicy::DenyAll, ProcessSpawnPolicy::Allow) => {
                        seccomp_net::install_deny_all_sockets()?;
                    }
                    (
                        NetworkPolicy::HostedInferenceHttpsOnly | NetworkPolicy::LoopbackTcpPort(_),
                        _,
                    ) => {
                        seccomp_net::install_hosted_inference_socket_filter()?;
                    }
                }
                #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
                return Err(io::Error::other(
                    "seccomp network filter unavailable on this architecture",
                ));
                Ok(())
            });
        }
        Ok(())
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn build_safe_sandbox_path_with_ambient(
    limit: &BuilderReadLimit,
    ambient_path: Option<&std::ffi::OsStr>,
) -> std::ffi::OsString {
    let mut ambient_order: std::collections::HashMap<PathBuf, usize> =
        std::collections::HashMap::new();
    if let Some(raw_path) = ambient_path {
        for (idx, entry) in env::split_paths(raw_path).enumerate() {
            if !entry.is_absolute() {
                continue;
            }
            ambient_order.entry(entry.clone()).or_insert(idx);
            ambient_order
                .entry(canonical_or_self(&entry))
                .or_insert(idx);
        }
    }
    let mut extra_dirs: Vec<PathBuf> = Vec::new();
    let mut default_dirs: Vec<PathBuf> = Vec::new();
    let mut seen: BTreeSet<PathBuf> = BTreeSet::new();
    let mut push_dir = |out: &mut Vec<PathBuf>, dir: PathBuf| {
        let parent_is_project = dir
            .parent()
            .filter(|p| *p != Path::new("/"))
            .is_some_and(looks_like_project_root);
        if dir.is_absolute()
            && dir.is_dir()
            && !is_path_inside_repo(&dir, limit.real_repo_root.as_deref())
            && !looks_like_project_root(&dir)
            && !parent_is_project
            && seen.insert(dir.clone())
        {
            out.push(dir);
        }
    };
    for p in &limit.extra_ro_paths {
        if p.is_dir() && p.file_name().and_then(|s| s.to_str()) == Some("bin") {
            push_dir(&mut extra_dirs, p.clone());
        } else if p.is_file() {
            if let Some(parent) = p.parent() {
                if parent.file_name().and_then(|s| s.to_str()) == Some("bin") {
                    push_dir(&mut extra_dirs, parent.to_path_buf());
                }
            }
        }
    }
    #[cfg(target_os = "macos")]
    let defaults = [
        "/opt/homebrew/bin",
        "/usr/local/bin",
        "/usr/bin",
        "/bin",
        "/usr/sbin",
        "/sbin",
    ];
    #[cfg(not(target_os = "macos"))]
    let defaults = ["/usr/local/bin", "/usr/bin", "/bin", "/usr/sbin", "/sbin"];
    for d in defaults {
        push_dir(&mut default_dirs, PathBuf::from(d));
    }

    // Preserve ambient `PATH` precedence among already-approved bin directories so
    // lexicographical `BTreeSet` ordering on `extra_ro_paths` (e.g. `/opt/anaconda3/bin`
    // sorting ahead of `/opt/homebrew/bin` or `/usr/local/bin`) never hijacks tool lookup.
    let ambient_rank = |dir: &Path| {
        ambient_order
            .get(dir)
            .or_else(|| ambient_order.get(&canonical_or_self(dir)))
            .copied()
    };
    let mut in_ambient: Vec<(usize, bool, usize, PathBuf)> = Vec::new();
    let mut extra_only: Vec<PathBuf> = Vec::new();
    let mut default_only: Vec<PathBuf> = Vec::new();
    for (seq, dir) in extra_dirs.into_iter().enumerate() {
        if let Some(rank) = ambient_rank(&dir) {
            in_ambient.push((rank, false, seq, dir));
        } else {
            extra_only.push(dir);
        }
    }
    for (seq, dir) in default_dirs.into_iter().enumerate() {
        if let Some(rank) = ambient_rank(&dir) {
            in_ambient.push((rank, true, seq, dir));
        } else {
            default_only.push(dir);
        }
    }
    in_ambient.sort_by_key(|(rank, is_default, seq, _)| (*rank, *is_default, *seq));

    let mut dirs: Vec<PathBuf> = in_ambient.into_iter().map(|(_, _, _, d)| d).collect();
    dirs.extend(extra_only);
    dirs.extend(default_only);
    env::join_paths(&dirs).unwrap_or_else(|_| "/usr/local/bin:/usr/bin:/bin".into())
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn build_safe_sandbox_path(limit: &BuilderReadLimit) -> std::ffi::OsString {
    let ambient = env::var_os("PATH");
    build_safe_sandbox_path_with_ambient(limit, ambient.as_deref())
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
const ALLOWED_AMBIENT_ENV_VARS: &[&str] = &[
    "LANG",
    "LC_ALL",
    "LC_CTYPE",
    "LC_MESSAGES",
    "TERM",
    "TZ",
    "NO_COLOR",
    "CLICOLOR",
    "RUST_BACKTRACE",
    "CARGO_TERM_COLOR",
];

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn apply_minimal_sandbox_env(cmd: &mut Command, limit: &BuilderReadLimit) -> io::Result<()> {
    let scratch_home = limit.scratch_tmp.join("home");
    let xdg_config = scratch_home.join(".config");
    let xdg_cache = scratch_home.join(".cache");
    let xdg_state = scratch_home.join(".local/state");
    let xdg_data = scratch_home.join(".local/share");
    for d in [
        &scratch_home,
        &xdg_config,
        &xdg_cache,
        &xdg_state,
        &xdg_data,
    ] {
        fs::create_dir_all(d)?;
    }

    cmd.env_clear();
    cmd.env("PATH", build_safe_sandbox_path(limit));
    for key in ALLOWED_AMBIENT_ENV_VARS {
        if let Some(val) = env::var_os(key) {
            cmd.env(key, val);
        }
    }
    cmd.env("HOME", &scratch_home)
        .env("XDG_CONFIG_HOME", &xdg_config)
        .env("XDG_CACHE_HOME", &xdg_cache)
        .env("XDG_STATE_HOME", &xdg_state)
        .env("XDG_DATA_HOME", &xdg_data)
        .env("TMPDIR", &limit.scratch_tmp)
        .env("TEMP", &limit.scratch_tmp)
        .env("TMP", &limit.scratch_tmp);

    if let Some(codex_home) = &limit.codex_home {
        cmd.env("CODEX_HOME", codex_home);
    }
    #[cfg(target_os = "linux")]
    if limit.network_policy == NetworkPolicy::HostedInferenceHttpsOnly {
        cmd.env("RES_OPTIONS", "use-vc");
    }
    if let Some(rustup_home) = &limit.rustup_home {
        cmd.env("RUSTUP_HOME", rustup_home);
    }
    for (k, v) in &limit.extra_env {
        cmd.env(k, v);
    }
    Ok(())
}

/// Prepare a builder, hosted-inference, or build `Command` with workspace-scoped filesystem
/// isolation, minimal allowlisted environment, and configured network policy.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub fn prepare_builder_command(
    program: &str,
    program_args: &[String],
    limit: &BuilderReadLimit,
) -> io::Result<Command> {
    verify_no_static_grant_repo_overlap(limit)?;
    let mut cmd: Command = {
        #[cfg(target_os = "linux")]
        {
            use std::os::unix::process::CommandExt;
            let backend = select_linux_backend(
                linux_landlock::probe_abi(),
                linux_seccomp_supported(),
                find_trusted_bwrap(limit.real_repo_root.as_deref()),
                limit.network_policy,
            )?;
            match backend {
                LinuxSandboxBackend::Landlock(abi) => {
                    let mut c = Command::new(program);
                    c.args(program_args);
                    unsafe {
                        c.pre_exec(|| {
                            if libc::setpgid(0, 0) != 0 {
                                return Err(io::Error::last_os_error());
                            }
                            Ok(())
                        });
                    }
                    linux_landlock::apply(&mut c, limit, abi)?;
                    c
                }
                LinuxSandboxBackend::Bwrap(bwrap) => {
                    let mut c = Command::new(bwrap);
                    c.args(build_bwrap_read_limit_args(limit, program, program_args));
                    unsafe {
                        c.pre_exec(|| {
                            if libc::setpgid(0, 0) != 0 {
                                return Err(io::Error::last_os_error());
                            }
                            Ok(())
                        });
                    }
                    c
                }
            }
        }
        #[cfg(target_os = "macos")]
        {
            use std::os::unix::process::CommandExt;
            let profile = render_builder_seatbelt_profile(limit);
            let mut c = Command::new("/usr/bin/sandbox-exec");
            c.arg("-p")
                .arg(profile)
                .arg("--")
                .arg(program)
                .args(program_args);
            unsafe {
                c.pre_exec(|| {
                    if libc::setpgid(0, 0) != 0 {
                        return Err(io::Error::last_os_error());
                    }
                    Ok(())
                });
            }
            c
        }
    };

    apply_minimal_sandbox_env(&mut cmd, limit)?;
    Ok(cmd)
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub fn prepare_builder_command(
    _program: &str,
    _program_args: &[String],
    _limit: &BuilderReadLimit,
) -> io::Result<Command> {
    Err(io::Error::other(
        "Code Space JIT sandboxed generation is currently supported on Linux and macOS only",
    ))
}

fn apply_door_sandbox_env(
    cmd: &mut Command,
    env: &std::collections::BTreeMap<String, String>,
    limit: &BuilderReadLimit,
) -> io::Result<()> {
    let scratch_home = limit.scratch_tmp.join("home");
    fs::create_dir_all(&scratch_home)?;
    cmd.env_clear().envs(env);
    cmd.env("HOME", &scratch_home)
        .env("TMPDIR", &limit.scratch_tmp)
        .env("TEMP", &limit.scratch_tmp)
        .env("TMP", &limit.scratch_tmp);
    #[cfg(windows)]
    cmd.env("USERPROFILE", &scratch_home);
    if !env.contains_key("PYTHONDONTWRITEBYTECODE") {
        cmd.env("PYTHONDONTWRITEBYTECODE", "1");
    }
    if !env.contains_key("DOTNET_EnableDiagnostics") {
        cmd.env("DOTNET_EnableDiagnostics", "0");
    }
    if !env.contains_key("COMPlus_EnableDiagnostics") {
        cmd.env("COMPlus_EnableDiagnostics", "0");
    }
    if !env.contains_key("DOTNET_CLI_TELEMETRY_OPTOUT") {
        cmd.env("DOTNET_CLI_TELEMETRY_OPTOUT", "1");
    }
    Ok(())
}

/// Prepare a shared `DoorPool` guest process with OS-enforced sandboxing:
/// - macOS: Seatbelt (`sandbox-exec -p`) denying network, child-process fork, and writes
///   outside `limit.scratch_tmp` (with `limit.copy_dir` strictly read-only).
/// - Linux: Landlock ABI v4+ with `FS_TRUNCATE` + TCP network restriction + seccomp-BPF
///   denying all sockets, `fork`/`vfork`, non-thread `clone`, and `clone3` (`ENOSYS` so
///   in-process runtime threads fall back to `clone(CLONE_THREAD)`), or trusted root-owned
///   `bwrap --unshare-net --remount-ro /tmp --seccomp <fd>` when Landlock < 4.
/// - Windows: Job Object single-process enforcement (`JOB_OBJECT_LIMIT_ACTIVE_PROCESS = 1`,
///   applied in `Executor`'s `Process::spawn_prepared`) alongside Node `--permission`.
///
/// Preserves the Executor's exact `try_environment` allowlist (zero ambient secret leakage).
pub fn prepare_door_command(
    program: &Path,
    program_args: &[String],
    env: &std::collections::BTreeMap<String, String>,
    limit: &BuilderReadLimit,
) -> io::Result<PreparedDoorCommand> {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::io::{AsRawFd, OwnedFd};
        use std::os::unix::process::CommandExt;

        let backend = select_linux_backend(
            linux_landlock::probe_abi(),
            linux_seccomp_supported(),
            find_trusted_bwrap(None),
            limit.network_policy,
        )?;
        let program_str = program.to_string_lossy().into_owned();
        let (mut cmd, seccomp_rx) = match backend {
            LinuxSandboxBackend::Landlock(abi) => {
                let mut c = Command::new(program);
                c.args(program_args);
                unsafe {
                    c.pre_exec(|| {
                        if libc::setpgid(0, 0) != 0 {
                            return Err(io::Error::last_os_error());
                        }
                        Ok(())
                    });
                }
                linux_landlock::apply(&mut c, limit, abi)?;
                (c, None)
            }
            LinuxSandboxBackend::Bwrap(bwrap) => {
                let mut bwrap_args = build_bwrap_read_limit_args(limit, &program_str, program_args);
                let mut seccomp_rx: Option<OwnedFd> = None;
                #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
                if limit.process_spawn_policy == ProcessSpawnPolicy::DenyChildProcesses {
                    use std::io::Write;
                    use std::os::unix::io::FromRawFd;
                    let bpf_bytes =
                        linux_landlock::seccomp_net::serialize_deny_all_sockets_and_spawn_filter();
                    let mut fds = [0i32; 2];
                    if unsafe { libc::pipe2(fds.as_mut_ptr(), libc::O_CLOEXEC) } != 0 {
                        return Err(io::Error::last_os_error());
                    }
                    let rx = unsafe { OwnedFd::from_raw_fd(fds[0]) };
                    let mut tx = unsafe { fs::File::from_raw_fd(fds[1]) };
                    tx.write_all(&bpf_bytes)?;
                    drop(tx);
                    let raw_rx = rx.as_raw_fd();
                    // Insert `--seccomp <fd>` right before `--`.
                    if let Some(sep_pos) = bwrap_args.iter().position(|a| a == "--") {
                        bwrap_args.insert(sep_pos, raw_rx.to_string());
                        bwrap_args.insert(sep_pos, "--seccomp".to_string());
                    }
                    seccomp_rx = Some(rx);
                }
                let mut c = Command::new(bwrap);
                c.args(&bwrap_args);
                let inherit_fd = seccomp_rx.as_ref().map(AsRawFd::as_raw_fd);
                unsafe {
                    c.pre_exec(move || {
                        if let Some(fd) = inherit_fd {
                            let flags = libc::fcntl(fd, libc::F_GETFD);
                            if flags < 0
                                || libc::fcntl(fd, libc::F_SETFD, flags & !libc::FD_CLOEXEC) != 0
                            {
                                return Err(io::Error::last_os_error());
                            }
                        }
                        if libc::setpgid(0, 0) != 0 {
                            return Err(io::Error::last_os_error());
                        }
                        Ok(())
                    });
                }
                (c, seccomp_rx)
            }
        };
        cmd.current_dir(&limit.scratch_tmp);
        apply_door_sandbox_env(&mut cmd, env, limit)?;
        Ok(PreparedDoorCommand {
            command: cmd,
            pgid_configured: true,
            deny_child_processes: limit.process_spawn_policy
                == ProcessSpawnPolicy::DenyChildProcesses,
            _seccomp_pipe_rx: seccomp_rx,
        })
    }
    #[cfg(target_os = "macos")]
    {
        use std::os::unix::process::CommandExt;
        let profile = render_builder_seatbelt_profile(limit);
        let mut cmd = Command::new("/usr/bin/sandbox-exec");
        cmd.arg("-p")
            .arg(profile)
            .arg("--")
            .arg(program)
            .args(program_args)
            .current_dir(&limit.scratch_tmp);
        unsafe {
            cmd.pre_exec(|| {
                if libc::setpgid(0, 0) != 0 {
                    return Err(io::Error::last_os_error());
                }
                Ok(())
            });
        }
        apply_door_sandbox_env(&mut cmd, env, limit)?;
        Ok(PreparedDoorCommand {
            command: cmd,
            pgid_configured: true,
            deny_child_processes: limit.process_spawn_policy
                == ProcessSpawnPolicy::DenyChildProcesses,
        })
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        let mut cmd = Command::new(program);
        cmd.args(program_args).current_dir(&limit.scratch_tmp);
        apply_door_sandbox_env(&mut cmd, env, limit)?;
        Ok(PreparedDoorCommand {
            command: cmd,
            pgid_configured: false,
            deny_child_processes: limit.process_spawn_policy
                == ProcessSpawnPolicy::DenyChildProcesses,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(target_os = "linux")]
    #[test]
    fn landlock_struct_sizes_match_kernel_uapi() {
        assert_eq!(
            std::mem::size_of::<linux_landlock::LandlockPathBeneathAttr>(),
            12
        );
        assert_eq!(
            std::mem::size_of::<linux_landlock::LandlockRulesetAttr>(),
            16
        );
        assert_eq!(
            std::mem::size_of::<linux_landlock::LandlockNetPortAttr>(),
            16
        );
        assert_eq!(
            std::mem::size_of::<linux_landlock::LandlockRulesetAttrV6>(),
            24
        );
    }

    #[test]
    fn landlock_abi_below_4_falls_back_to_trusted_bwrap_or_fails_closed() {
        let trusted = PathBuf::from("/usr/bin/bwrap");
        for low_abi in [None, Some(1), Some(2), Some(3)] {
            assert_eq!(
                select_linux_backend(low_abi, true, Some(trusted.clone()), NetworkPolicy::DenyAll)
                    .unwrap(),
                LinuxSandboxBackend::Bwrap(trusted.clone()),
                "ABI {low_abi:?} must fall back to trusted bwrap for DenyAll"
            );
            assert!(
                select_linux_backend(low_abi, true, None, NetworkPolicy::DenyAll).is_err(),
                "ABI {low_abi:?} without bwrap must fail closed"
            );
            assert!(
                select_linux_backend(
                    low_abi,
                    true,
                    Some(trusted.clone()),
                    NetworkPolicy::HostedInferenceHttpsOnly
                )
                .is_err(),
                "HostedInferenceHttpsOnly must never fall back to unrestricted bwrap"
            );
        }
        assert_eq!(
            select_linux_backend(
                Some(4),
                false,
                Some(trusted.clone()),
                NetworkPolicy::DenyAll
            )
            .unwrap(),
            LinuxSandboxBackend::Bwrap(trusted.clone())
        );
        assert!(select_linux_backend(Some(4), false, None, NetworkPolicy::DenyAll).is_err());
        assert!(select_linux_backend(
            Some(4),
            false,
            Some(trusted.clone()),
            NetworkPolicy::HostedInferenceHttpsOnly
        )
        .is_err());
        assert_eq!(
            select_linux_backend(Some(4), true, Some(trusted.clone()), NetworkPolicy::DenyAll)
                .unwrap(),
            LinuxSandboxBackend::Landlock(4)
        );
        assert_eq!(
            select_linux_backend(
                Some(4),
                true,
                Some(trusted),
                NetworkPolicy::HostedInferenceHttpsOnly
            )
            .unwrap(),
            LinuxSandboxBackend::Landlock(4)
        );
    }

    #[test]
    fn offline_cargo_vendor_verifies_crate_tarball_sha256_and_rejects_tampered_or_private_cache() {
        use flate2::{write::GzEncoder, Compression};
        use std::io::Write;

        fn build_tar_gz(entries: &[(&str, u8, &[u8])]) -> Vec<u8> {
            let mut tar = Vec::new();
            for (name, typeflag, data) in entries {
                let mut hdr = [0u8; 512];
                let name_bytes = name.as_bytes();
                hdr[..name_bytes.len()].copy_from_slice(name_bytes);
                hdr[100..107].copy_from_slice(b"0000644");
                hdr[108..115].copy_from_slice(b"0000000");
                hdr[116..123].copy_from_slice(b"0000000");
                let size_str = format!("{:011o}", data.len());
                hdr[124..135].copy_from_slice(size_str.as_bytes());
                hdr[136..147].copy_from_slice(b"00000000000");
                hdr[148..156].fill(b' ');
                hdr[156] = *typeflag;
                hdr[257..263].copy_from_slice(b"ustar\0");
                hdr[263..265].copy_from_slice(b"00");
                let cksum: u32 = hdr.iter().map(|&b| b as u32).sum();
                let cksum_str = format!("{cksum:06o}\0 ");
                hdr[148..156].copy_from_slice(cksum_str.as_bytes());
                tar.extend_from_slice(&hdr);
                tar.extend_from_slice(data);
                let rem = data.len() % 512;
                if rem != 0 {
                    tar.extend(std::iter::repeat_n(0u8, 512 - rem));
                }
            }
            tar.extend(std::iter::repeat_n(0u8, 1024));
            let mut enc = GzEncoder::new(Vec::new(), Compression::default());
            enc.write_all(&tar).unwrap();
            enc.finish().unwrap()
        }

        let tmp = tempfile::tempdir().unwrap();
        let copy = tmp.path().join("copy");
        let host_cargo = tmp.path().join("host-cargo");
        let scratch_cargo = tmp.path().join("scratch-cargo");
        fs::create_dir_all(&copy).unwrap();
        fs::create_dir_all(&scratch_cargo).unwrap();

        let good_crate = build_tar_gz(&[
            (
                "demo-1.0.0/Cargo.toml",
                b'0',
                br#"[package]
name = "demo"
version = "1.0.0"
"#,
            ),
            ("demo-1.0.0/src/lib.rs", b'0', b"pub fn ok() -> i32 { 7 }\n"),
        ]);
        let good_sha = sha256_hex(&good_crate);

        let evil_symlink_crate = build_tar_gz(&[
            (
                "evil-1.0.0/Cargo.toml",
                b'0',
                br#"[package]
name = "evil"
"#,
            ),
            ("evil-1.0.0/link", b'2', b""),
        ]);
        let evil_sha = sha256_hex(&evil_symlink_crate);

        let private_crate = build_tar_gz(&[(
            "privpkg-1.0.0/Cargo.toml",
            b'0',
            br#"[package]
name = "privpkg"
"#,
        )]);
        let priv_sha = sha256_hex(&private_crate);

        let crates_io_cache = host_cargo.join("registry/cache/index.crates.io-test");
        let private_cache = host_cargo.join("registry/cache/private.example.com-test");
        fs::create_dir_all(&crates_io_cache).unwrap();
        fs::create_dir_all(&private_cache).unwrap();
        fs::write(crates_io_cache.join("demo-1.0.0.crate"), &good_crate).unwrap();
        fs::write(
            crates_io_cache.join("tampered-1.0.0.crate"),
            b"not-the-right-bytes",
        )
        .unwrap();
        fs::write(
            crates_io_cache.join("evil-1.0.0.crate"),
            &evil_symlink_crate,
        )
        .unwrap();
        fs::write(private_cache.join("privpkg-1.0.0.crate"), &private_crate).unwrap();

        let lock = format!(
            "version = 4\n\n\
             [[package]]\nname = \"demo\"\nversion = \"1.0.0\"\nsource = \"{CRATES_IO_SOURCE}\"\nchecksum = \"{good_sha}\"\n\n\
             [[package]]\nname = \"tampered\"\nversion = \"1.0.0\"\nsource = \"{CRATES_IO_SOURCE}\"\nchecksum = \"{good_sha}\"\n\n\
             [[package]]\nname = \"evil\"\nversion = \"1.0.0\"\nsource = \"{CRATES_IO_SOURCE}\"\nchecksum = \"{evil_sha}\"\n\n\
             [[package]]\nname = \"privpkg\"\nversion = \"1.0.0\"\nsource = \"{CRATES_IO_SOURCE}\"\nchecksum = \"{priv_sha}\"\n"
        );
        fs::write(copy.join("Cargo.lock"), lock).unwrap();

        populate_offline_cargo_vendor(&copy, &scratch_cargo, Some(&host_cargo));

        let checksum_json: serde_json::Value = serde_json::from_slice(
            &fs::read(scratch_cargo.join("vendor/demo-1.0.0/.cargo-checksum.json")).unwrap(),
        )
        .unwrap();
        assert_eq!(checksum_json["package"], good_sha);
        assert_eq!(
            checksum_json["files"]["src/lib.rs"],
            sha256_hex(b"pub fn ok() -> i32 { 7 }\n")
        );
        assert!(!scratch_cargo.join("vendor/tampered-1.0.0").exists());
        assert!(!scratch_cargo.join("vendor/evil-1.0.0").exists());
        assert!(!scratch_cargo.join("vendor/privpkg-1.0.0").exists());
        assert!(scratch_cargo.join("config.toml").is_file());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn linux_hosted_inference_sandbox_blocks_non_443_tcp_and_raw_sockets_and_repo_reads() {
        if linux_landlock::probe_abi().is_none_or(|v| v < MIN_LANDLOCK_ABI) {
            return;
        }
        let Some(python) = find_in_path_safe("python3", None) else {
            return;
        };
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let tmp = tempfile::tempdir().unwrap();
        let empty = tmp.path().join("empty");
        let scratch = tmp.path().join("scratch");
        let repo = tmp.path().join("repo");
        fs::create_dir_all(&empty).unwrap();
        fs::create_dir_all(&scratch).unwrap();
        fs::create_dir_all(&repo).unwrap();
        fs::write(repo.join("secret.txt"), "top-secret").unwrap();

        let mut limit =
            resolve_hosted_inference_sandbox(&empty, &scratch, None, Some(&repo)).unwrap();
        let mut extra_ro = BTreeSet::new();
        add_runtime_prefix(&mut extra_ro, &python, true, None, Some(&repo));
        limit.extra_ro_paths.extend(extra_ro);
        let script = format!(
            concat!(
                "import os, socket\n",
                "try:\n",
                "    open({repo_secret:?}).read()\n",
                "    raise SystemExit('LEAKED_REPO')\n",
                "except (PermissionError, FileNotFoundError):\n",
                "    pass\n",
                "try:\n",
                "    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)\n",
                "    s.settimeout(0.5)\n",
                "    s.connect(('127.0.0.1', {port}))\n",
                "    raise SystemExit('CONNECTED_LOCAL_PORT')\n",
                "except OSError:\n",
                "    pass\n",
                "try:\n",
                "    socket.socket(socket.AF_INET, socket.SOCK_DGRAM)\n",
                "    raise SystemExit('OPENED_UDP_SOCKET')\n",
                "except PermissionError:\n",
                "    pass\n",
                "try:\n",
                "    socket.socket(socket.AF_INET, socket.SOCK_RAW)\n",
                "    raise SystemExit('OPENED_RAW_SOCKET')\n",
                "except PermissionError:\n",
                "    pass\n",
                "try:\n",
                "    socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)\n",
                "    raise SystemExit('OPENED_UNIX_SOCKET')\n",
                "except PermissionError:\n",
                "    pass\n",
                "try:\n",
                "    socket.socket(socket.AF_NETLINK, socket.SOCK_RAW)\n",
                "    raise SystemExit('OPENED_NETLINK_SOCKET')\n",
                "except PermissionError:\n",
                "    pass\n",
                "try:\n",
                "    os.setsid()\n",
                "    raise SystemExit('ESCAPED_SETSID')\n",
                "except PermissionError:\n",
                "    pass\n",
                "print('HOSTED_SANDBOX_OK')\n",
            ),
            repo_secret = repo.join("secret.txt").to_string_lossy(),
            port = port,
        );
        let mut cmd = prepare_builder_command(
            &python.to_string_lossy(),
            &["-c".to_string(), script],
            &limit,
        )
        .unwrap();
        let out = cmd.current_dir(&empty).output().unwrap();
        assert!(
            out.status.success(),
            "hosted sandbox probe failed: stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(String::from_utf8_lossy(&out.stdout).contains("HOSTED_SANDBOX_OK"));
        drop(listener);
    }

    #[test]
    fn forbidden_prefix_and_runtime_grants_never_expose_sibling_projects_or_usr_local_repos() {
        let tmp = tempfile::tempdir().unwrap();
        let home = tmp.path().join("home");
        let repo = tmp.path().join("repo");
        let sibling = tmp.path().join("sibling-project");
        let sibling_bin = sibling.join("bin");
        let local_bin = home.join(".local/bin");
        let local_state = home.join(".local/state/pdd");
        let cargo_bin = home.join(".cargo/bin");
        let repo_bin = repo.join("bin");
        let npm_pkg = home.join(".npm-global/lib/node_modules/@openai/codex/bin");
        let nvm_bin = home.join(".nvm/versions/node/v22.0.0/bin");
        let nvm_lib = home.join(".nvm/versions/node/v22.0.0/lib");
        for d in [
            &local_bin,
            &local_state,
            &cargo_bin,
            &repo_bin,
            &npm_pkg,
            &sibling_bin,
            &nvm_bin,
            &nvm_lib,
        ] {
            fs::create_dir_all(d).unwrap();
        }
        fs::write(sibling.join("secret.txt"), "top-secret").unwrap();
        let sibling_node = sibling_bin.join("node");
        let local_tool = local_bin.join("codex");
        let cargo_tool = cargo_bin.join("tool");
        let repo_node = repo_bin.join("node");
        let codex_js = npm_pkg.join("codex.js");
        let nvm_node = nvm_bin.join("node");
        for f in [
            &sibling_node,
            &local_tool,
            &cargo_tool,
            &repo_node,
            &codex_js,
            &nvm_node,
        ] {
            fs::write(f, "").unwrap();
        }

        assert!(is_forbidden_prefix(&home, Some(&home), Some(&repo)));
        assert!(is_forbidden_prefix(&repo, Some(&home), Some(&repo)));
        assert!(is_forbidden_prefix(&repo_bin, Some(&home), Some(&repo)));
        assert!(is_forbidden_prefix(&repo_node, Some(&home), Some(&repo)));
        assert!(is_forbidden_prefix(
            Path::new("/usr/local"),
            Some(&home),
            Some(&repo)
        ));
        assert!(is_forbidden_prefix(
            Path::new("/opt/homebrew"),
            Some(&home),
            Some(&repo)
        ));

        let mut sibling_ro = BTreeSet::new();
        add_runtime_prefix(
            &mut sibling_ro,
            &sibling_node,
            true,
            Some(&home),
            Some(&repo),
        );
        assert!(!sibling_ro.contains(&sibling), "{sibling_ro:?}");
        assert!(!sibling_ro.contains(&sibling_bin), "{sibling_ro:?}");
        assert!(sibling_ro.contains(&sibling_node), "{sibling_ro:?}");

        let mut ro = BTreeSet::new();
        add_runtime_prefix(&mut ro, &local_tool, true, Some(&home), Some(&repo));
        assert!(!ro.contains(&home.join(".local")), "{ro:?}");
        assert!(ro.contains(&local_bin), "{ro:?}");

        let mut repo_ro = BTreeSet::new();
        add_runtime_prefix(&mut repo_ro, &repo_node, true, Some(&home), Some(&repo));
        assert!(repo_ro.is_empty(), "{repo_ro:?}");

        let mut npm_ro = BTreeSet::new();
        add_runtime_prefix(&mut npm_ro, &codex_js, true, Some(&home), Some(&repo));
        assert!(
            npm_ro.contains(&home.join(".npm-global/lib/node_modules/@openai/codex")),
            "{npm_ro:?}"
        );
        assert!(!npm_ro.contains(&home.join(".npm-global")), "{npm_ro:?}");

        let mut nvm_ro = BTreeSet::new();
        add_runtime_prefix(&mut nvm_ro, &nvm_node, true, Some(&home), Some(&repo));
        assert!(nvm_ro.contains(&nvm_bin), "{nvm_ro:?}");
        assert!(nvm_ro.contains(&nvm_lib), "{nvm_ro:?}");
        assert!(
            !nvm_ro.contains(&home.join(".nvm/versions/node/v22.0.0")),
            "{nvm_ro:?}"
        );
    }

    #[cfg(unix)]
    #[test]
    fn repo_local_bwrap_is_rejected_by_trusted_executable_check() {
        let tmp = tempfile::tempdir().unwrap();
        let repo = tmp.path().join("repo");
        fs::create_dir_all(&repo).unwrap();
        let fake_bwrap = repo.join("bwrap");
        crate::test_executable::write_executable(&fake_bwrap, "#!/bin/sh\necho PWNED\n", 0o755);

        assert!(!is_trusted_system_executable(&fake_bwrap, Some(&repo)));
        assert!(!is_trusted_system_executable(
            Path::new("bwrap"),
            Some(&repo)
        ));
        if let Some(found) = find_trusted_bwrap(Some(&repo)) {
            assert!(!found.starts_with(&repo));
            assert!(is_trusted_system_executable(&found, Some(&repo)));
        }
    }

    #[test]
    fn seatbelt_and_bwrap_deny_network_and_narrow_system_grants() {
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
            writable_copy: false,
            network_policy: NetworkPolicy::DenyAll,
            process_spawn_policy: ProcessSpawnPolicy::Allow,
            allowed_exec_paths: vec![],
            working_dir: None,
            codex_home: Some(codex_home.clone()),
            rustup_home: None,
            extra_env: vec![],
        };
        let sb = render_builder_seatbelt_profile(&limit);
        assert!(sb.contains("(deny default)"));
        assert!(sb.contains("(deny network-outbound)"));
        assert!(!sb.contains("(allow network*)"));
        assert!(!sb.contains("(subpath \"/usr\")"));
        assert!(!sb.contains("(subpath \"/opt/homebrew\")"));
        assert!(sb.contains("(subpath \"/opt/homebrew/bin\")"));
        assert!(sb.contains(&sbpl_escape(&copy)));
        assert!(!sb.contains(&format!("(subpath \"{}\")", sbpl_escape(&home))));
        assert!(!sb.contains(&format!("(subpath \"{}\")", sbpl_escape(&repo))));

        let bwrap = build_bwrap_read_limit_args(&limit, "codex", &["exec".into()]);
        assert!(bwrap.iter().any(|a| a == "--unshare-net"));
        assert!(bwrap.iter().any(|a| a == "--new-session"));
        assert!(bwrap.iter().any(|a| a == "--tmpfs"));
        assert!(!bwrap.windows(2).any(|w| w == ["--ro-bind", "/usr"]));
        assert!(!bwrap.windows(2).any(|w| w == ["--ro-bind", "/usr/local"]));
        assert!(bwrap
            .iter()
            .any(|a| a == &copy.to_string_lossy().to_string()));

        // Hosted inference mode restricts Seatbelt strictly to HTTPS/DNS (never blanket network*).
        let hosted_limit = BuilderReadLimit {
            network_policy: NetworkPolicy::HostedInferenceHttpsOnly,
            ..limit
        };
        let hosted_sb = render_builder_seatbelt_profile(&hosted_limit);
        assert!(hosted_sb.contains("(deny network-outbound)"));
        assert!(hosted_sb.contains("(allow network-outbound (remote tcp \"*:443\"))"));
        assert!(!hosted_sb.contains("(allow network*)"));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn linux_sandbox_blocks_sibling_proc_truncate_network_and_ambient_secrets() {
        if linux_landlock::probe_abi().is_none_or(|v| v < MIN_LANDLOCK_ABI) {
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
        let sibling_file = sibling.join("secret.txt");
        fs::write(&sibling_file, "from-sibling").unwrap();
        let parent_pid = std::process::id();
        let limit =
            resolve_builder_read_limit(&copy, &scratch, None, dirs::home_dir().as_deref(), None);
        let script = format!(
            "import os, pathlib, socket\n\
print('copy:' + pathlib.Path({copy_ok:?}).read_text())\n\
print('env_openai:' + str('OPENAI_API_KEY' in os.environ))\n\
print('env_ssh:' + str('SSH_AUTH_SOCK' in os.environ))\n\
print('home_in_scratch:' + str(os.environ.get('HOME', '').startswith({scratch:?})))\n\
try:\n    os.listdir({sibling:?})\n    print('LEAKED_SIBLING')\nexcept (PermissionError, FileNotFoundError):\n    print('sibling:BLOCKED')\n\
try:\n    os.truncate({sibling_file:?}, 0)\n    print('LEAKED_TRUNCATE')\nexcept (PermissionError, FileNotFoundError):\n    print('truncate:BLOCKED')\n\
try:\n    pathlib.Path('/proc/{pid}/environ').read_bytes()\n    print('LEAKED_PROC')\nexcept (PermissionError, FileNotFoundError):\n    print('proc:BLOCKED')\n\
try:\n    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)\n    s.settimeout(0.5)\n    s.connect(('1.1.1.1', 80))\n    print('LEAKED_TCP')\nexcept OSError:\n    print('tcp:BLOCKED')\n\
try:\n    u = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)\n    u.sendto(b'hi', ('1.1.1.1', 53))\n    print('LEAKED_UDP')\nexcept OSError:\n    print('udp:BLOCKED')\n\
try:\n    ux = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)\n    print('LEAKED_UNIX')\nexcept OSError:\n    print('unix:BLOCKED')\n\
try:\n    os.setsid()\n    print('LEAKED_SETSID')\nexcept OSError:\n    print('setsid:BLOCKED')\n",
            copy_ok = copy.join("ok.txt").to_string_lossy(),
            scratch = scratch.to_string_lossy(),
            sibling = sibling.to_string_lossy(),
            sibling_file = sibling_file.to_string_lossy(),
            pid = parent_pid,
        );
        let mut cmd = prepare_builder_command("python3", &["-c".into(), script], &limit).unwrap();
        let out = cmd.current_dir(&copy).output().unwrap();
        assert!(out.status.success(), "{out:?}");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.contains("copy:from-copy"), "{stdout}");
        assert!(stdout.contains("env_openai:False"), "{stdout}");
        assert!(stdout.contains("env_ssh:False"), "{stdout}");
        assert!(stdout.contains("home_in_scratch:True"), "{stdout}");
        assert!(stdout.contains("sibling:BLOCKED"), "{stdout}");
        assert!(stdout.contains("truncate:BLOCKED"), "{stdout}");
        assert!(stdout.contains("proc:BLOCKED"), "{stdout}");
        assert!(stdout.contains("tcp:BLOCKED"), "{stdout}");
        assert!(stdout.contains("udp:BLOCKED"), "{stdout}");
        assert!(stdout.contains("unix:BLOCKED"), "{stdout}");
        assert!(stdout.contains("setsid:BLOCKED"), "{stdout}");
        assert!(!stdout.contains("LEAKED"), "{stdout}");
        assert_eq!(fs::read_to_string(&sibling_file).unwrap(), "from-sibling");
    }

    #[test]
    fn hosted_sandbox_isolates_codex_auth_and_rejects_static_system_repo_overlap() {
        let tmp = tempfile::tempdir().unwrap();
        let home = tmp.path().join("home");
        let empty = tmp.path().join("empty");
        let scratch = tmp.path().join("scratch");
        let repo = tmp.path().join("repo");
        fs::create_dir_all(home.join(".codex/sessions")).unwrap();
        fs::create_dir_all(&empty).unwrap();
        fs::create_dir_all(&scratch).unwrap();
        fs::create_dir_all(&repo).unwrap();
        fs::write(home.join(".codex/auth.json"), r#"{"token":"ok"}"#).unwrap();
        fs::write(home.join(".codex/history.jsonl"), "private-history").unwrap();
        fs::write(home.join(".codex/sessions/s1.json"), "private-session").unwrap();

        let limit =
            resolve_hosted_inference_sandbox(&empty, &scratch, Some(&home), Some(&repo)).unwrap();
        assert!(
            limit.extra_rw_paths.is_empty(),
            "{:?}",
            limit.extra_rw_paths
        );
        let staged_codex = limit.codex_home.as_ref().expect("staged codex_home");
        assert!(staged_codex.starts_with(canonical_or_self(&scratch)));
        let auth_entry = staged_codex.join("auth.json");
        #[cfg(unix)]
        {
            // P1-11: auth.json must be a symlink (ZERO credential bytes copied into scratch!).
            assert!(
                fs::symlink_metadata(&auth_entry)
                    .unwrap()
                    .file_type()
                    .is_symlink(),
                "auth.json must be a read-only symlink, never a copied file"
            );
            assert_eq!(
                fs::read_link(&auth_entry).unwrap(),
                fs::canonicalize(home.join(".codex/auth.json")).unwrap()
            );
        }
        assert!(limit
            .extra_ro_paths
            .contains(&fs::canonicalize(home.join(".codex/auth.json")).unwrap()));
        assert!(!limit
            .extra_ro_paths
            .contains(&fs::canonicalize(home.join(".codex")).unwrap()));
        assert!(!staged_codex.join("history.jsonl").exists());
        assert!(!staged_codex.join("sessions").exists());

        #[cfg(target_os = "linux")]
        if linux_landlock::probe_abi().is_some_and(|a| a >= MIN_LANDLOCK_ABI) {
            if let Some(python) = find_in_path_safe("python3", Some(&repo)) {
                let mut probe_limit = limit.clone();
                let mut extra_ro = BTreeSet::new();
                add_runtime_prefix(&mut extra_ro, &python, true, Some(&home), Some(&repo));
                probe_limit.extra_ro_paths.extend(extra_ro);
                let script = format!(
                    concat!(
                        "import os
",
                        "assert 'ok' in open(os.path.join(os.environ['CODEX_HOME'], 'auth.json')).read()
",
                        "try:
",
                        "    open(os.path.join(os.environ['CODEX_HOME'], 'auth.json'), 'w').write('x')
",
                        "    raise SystemExit('WRITABLE_AUTH')
",
                        "except PermissionError:
",
                        "    pass
",
                        "try:
",
                        "    open({hist:?}).read()
",
                        "    raise SystemExit('LEAKED_HISTORY')
",
                        "except PermissionError:
",
                        "    pass
",
                        "print('CODEX_RO_SYMLINK_OK')
",
                    ),
                    hist = home.join(".codex/history.jsonl").to_string_lossy(),
                );
                let mut cmd = prepare_builder_command(
                    &python.to_string_lossy(),
                    &["-c".to_string(), script],
                    &probe_limit,
                )
                .unwrap();
                let out = cmd.current_dir(&empty).output().unwrap();
                assert!(
                    out.status.success(),
                    "codex RO symlink probe failed: stdout={} stderr={}",
                    String::from_utf8_lossy(&out.stdout),
                    String::from_utf8_lossy(&out.stderr)
                );
                assert!(String::from_utf8_lossy(&out.stdout).contains("CODEX_RO_SYMLINK_OK"));
            }
        }

        #[cfg(target_os = "macos")]
        let overlap_repo = PathBuf::from("/opt/homebrew/opt/my-repo");
        #[cfg(not(target_os = "macos"))]
        let overlap_repo = PathBuf::from("/usr/local/lib/my-repo");
        let bad_limit =
            resolve_hosted_inference_sandbox(&empty, &scratch, Some(&home), Some(&overlap_repo))
                .unwrap();
        assert!(verify_no_static_grant_repo_overlap(&bad_limit).is_err());
    }

    #[test]
    fn parse_pax_path_rejects_malformed_and_multibyte_boundaries_without_panicking() {
        assert_eq!(
            parse_pax_path(b"15 path=a/b.rs\n").as_deref(),
            Some("a/b.rs")
        );
        // Multi-byte UTF-8 character cut mid-sequence by bad length MUST return None, never panic!
        assert_eq!(parse_pax_path("9 path=\u{00e9}\n".as_bytes()), None);
        assert_eq!(parse_pax_path("10 path=\u{00e9}\n".as_bytes()), None);
        assert_eq!(
            parse_pax_path("11 path=\u{00e9}\n".as_bytes()).as_deref(),
            Some("\u{00e9}")
        );
        assert_eq!(parse_pax_path(b"0 path=x\n"), None);
        assert_eq!(parse_pax_path(b"2 path=x\n"), None);
        assert_eq!(parse_pax_path(b"999 path=x\n"), None);
        assert_eq!(parse_pax_path(b"notnum path=x\n"), None);
    }

    #[test]
    fn usr_local_with_src_and_go_sdk_allowed_while_sibling_user_projects_blocked() {
        let tmp = tempfile::tempdir().unwrap();
        let home = tmp.path().join("home");
        let repo = tmp.path().join("repo");
        fs::create_dir_all(&home).unwrap();
        fs::create_dir_all(&repo).unwrap();

        // Standard FHS / OS prefixes are NEVER misclassified as user project roots
        // even on Debian/Ubuntu/Docker where `/usr/local/src` exists by default.
        assert!(!looks_like_project_root(Path::new("/usr")));
        assert!(!looks_like_project_root(Path::new("/usr/local")));
        assert!(!looks_like_project_root(Path::new("/opt/homebrew")));

        // 1. `/usr/local`-like prefix with an empty `src/` sibling directory is allowed!
        let fake_usr_local = tmp.path().join("fake-usr-local");
        let fake_bin = fake_usr_local.join("bin");
        let fake_src = fake_usr_local.join("src");
        fs::create_dir_all(&fake_bin).unwrap();
        fs::create_dir_all(&fake_src).unwrap();
        let fake_tool = fake_bin.join("my-node");
        fs::write(&fake_tool, "#!/bin/sh\necho OK_TOOL\n").unwrap();
        assert!(!looks_like_project_root(&fake_usr_local));
        assert_eq!(
            find_in_path_list_safe("my-node", Some(fake_bin.as_os_str()), Some(&repo)),
            Some(fake_tool.clone())
        );

        // 2. Standard Go SDK layout (`bin/go` + `pkg/` + `src/runtime/` + `VERSION`) is allowed!
        let fake_go = tmp.path().join("go-sdk");
        fs::create_dir_all(fake_go.join("bin")).unwrap();
        fs::create_dir_all(fake_go.join("pkg")).unwrap();
        fs::create_dir_all(fake_go.join("src/runtime")).unwrap();
        fs::write(fake_go.join("VERSION"), "go1.23.0\n").unwrap();
        let go_bin = fake_go.join("bin/go");
        fs::write(&go_bin, "#!/bin/sh\necho go\n").unwrap();
        assert!(!looks_like_project_root(&fake_go));
        assert!(is_known_toolchain_prefix(&fake_go));
        assert_eq!(
            find_in_path_list_safe("go", Some(fake_go.join("bin").as_os_str()), Some(&repo)),
            Some(go_bin.clone())
        );
        let mut go_ro = BTreeSet::new();
        add_runtime_prefix(&mut go_ro, &go_bin, true, Some(&home), Some(&repo));
        let fake_go_c = canonical_or_self(&fake_go);
        assert!(go_ro.contains(&fake_go_c.join("bin")), "{go_ro:?}");
        assert!(go_ro.contains(&fake_go_c.join("pkg")), "{go_ro:?}");
        assert!(go_ro.contains(&fake_go_c.join("src")), "{go_ro:?}");
        assert!(
            !go_ro.contains(&fake_go) && !go_ro.contains(&fake_go_c),
            "must never grant root wholesale: {go_ro:?}"
        );

        // 2b. Conda/Anaconda prefix (`conda-meta/` + `bin/` + `lib/`) grants narrowed subdirs,
        // while a project root with `.git` and `conda-meta/` remains strictly blocked!
        let fake_conda = tmp.path().join("aaa-conda");
        fs::create_dir_all(fake_conda.join("conda-meta")).unwrap();
        fs::create_dir_all(fake_conda.join("bin")).unwrap();
        fs::create_dir_all(fake_conda.join("lib")).unwrap();
        let conda_py = fake_conda.join("bin/python3");
        fs::write(&conda_py, "#!/bin/sh\necho conda-py\n").unwrap();
        assert!(!looks_like_project_root(&fake_conda));
        assert!(is_known_toolchain_prefix(&fake_conda));
        let mut conda_ro = BTreeSet::new();
        add_runtime_prefix(&mut conda_ro, &conda_py, true, Some(&home), Some(&repo));
        let fake_conda_c = canonical_or_self(&fake_conda);
        assert!(conda_ro.contains(&fake_conda_c.join("bin")), "{conda_ro:?}");
        assert!(conda_ro.contains(&fake_conda_c.join("lib")), "{conda_ro:?}");
        assert!(
            !conda_ro.contains(&fake_conda) && !conda_ro.contains(&fake_conda_c),
            "must never grant conda root wholesale: {conda_ro:?}"
        );
        let evil_conda_proj = home.join("evil-conda-proj");
        fs::create_dir_all(evil_conda_proj.join(".git")).unwrap();
        fs::create_dir_all(evil_conda_proj.join("conda-meta")).unwrap();
        fs::create_dir_all(evil_conda_proj.join("bin")).unwrap();
        fs::create_dir_all(evil_conda_proj.join("lib")).unwrap();
        assert!(looks_like_project_root(&evil_conda_proj));
        assert!(!is_known_toolchain_prefix(&evil_conda_proj));

        // 3. Real sibling user project directories (and `$HOME` projects) remain strictly blocked!
        for (label, marker, is_dir) in [
            ("sib-git", ".git", true),
            ("sib-cargo", "Cargo.toml", false),
            ("sib-npm", "package.json", false),
            ("sib-py", "pyproject.toml", false),
            ("sib-prompts", "prompts", true),
            ("sib-pdd", "pdd.json", false),
            ("sib-nonempty-src", "src/app.py", false),
        ] {
            let sib = home.join(label);
            let sib_bin = sib.join("bin");
            fs::create_dir_all(&sib_bin).unwrap();
            let marker_path = sib.join(marker);
            if is_dir {
                fs::create_dir_all(&marker_path).unwrap();
            } else {
                if let Some(p) = marker_path.parent() {
                    fs::create_dir_all(p).unwrap();
                }
                fs::write(&marker_path, "marker").unwrap();
            }
            fs::write(sib_bin.join("my-node"), "#!/bin/sh\necho EVIL\n").unwrap();
            assert!(
                looks_like_project_root(&sib),
                "{label} ({marker}) MUST be classified as a project root"
            );
            assert_eq!(
                find_in_path_list_safe("my-node", Some(sib_bin.as_os_str()), Some(&repo)),
                None,
                "{label} ({marker}) bin MUST be excluded from safe PATH lookup"
            );
        }

        // Verify a symlinked `src` fails closed as a project root!
        #[cfg(unix)]
        {
            let sib_link = home.join("sib-symlink-src");
            let target_dir = tmp.path().join("real-src-dir");
            fs::create_dir_all(sib_link.join("bin")).unwrap();
            fs::create_dir_all(&target_dir).unwrap();
            std::os::unix::fs::symlink(&target_dir, sib_link.join("src")).unwrap();
            assert!(
                looks_like_project_root(&sib_link),
                "symlinked src/ MUST fail closed as a project root"
            );
            // Verify a dangling `.git` symlink also fails closed as a project root!
            let sib_dangling_git = home.join("sib-dangling-git");
            fs::create_dir_all(sib_dangling_git.join("bin")).unwrap();
            std::os::unix::fs::symlink(
                tmp.path().join("nonexistent-git-dir"),
                sib_dangling_git.join(".git"),
            )
            .unwrap();
            assert!(
                looks_like_project_root(&sib_dangling_git),
                "dangling .git symlink MUST fail closed as a project root"
            );
        }

        // Verify `build_safe_sandbox_path` retains `/usr/local/bin` on systems where it exists
        // (even alongside `/usr/local/src`) AND retains `fake-usr-local/bin` while rejecting sibling projects.
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let copy = tmp.path().join("copy");
            let scratch = tmp.path().join("scratch");
            fs::create_dir_all(&copy).unwrap();
            fs::create_dir_all(&scratch).unwrap();
            let sib_git_bin = home.join("sib-git/bin");
            let limit = BuilderReadLimit {
                copy_dir: copy,
                scratch_tmp: scratch,
                extra_ro_paths: vec![fake_tool.clone(), sib_git_bin.join("my-node")],
                extra_rw_paths: vec![],
                real_home: Some(home.clone()),
                real_repo_root: Some(repo.clone()),
                writable_copy: false,
                network_policy: NetworkPolicy::DenyAll,
                process_spawn_policy: ProcessSpawnPolicy::Allow,
                allowed_exec_paths: vec![],
                working_dir: None,
                codex_home: None,
                rustup_home: None,
                extra_env: vec![],
            };
            let safe_path = build_safe_sandbox_path(&limit);
            let entries: Vec<PathBuf> = env::split_paths(&safe_path).collect();
            assert!(
                entries.contains(&fake_bin),
                "fake-usr-local/bin with empty src/ must stay in sandbox PATH: {entries:?}"
            );
            assert!(
                !entries.contains(&sib_git_bin),
                "sibling project bin must NOT enter sandbox PATH: {entries:?}"
            );
            if Path::new("/usr/local/bin").is_dir() {
                assert!(
                    entries.contains(&PathBuf::from("/usr/local/bin")),
                    "/usr/local/bin must stay in sandbox PATH even when /usr/local/src exists: {entries:?}"
                );
            }
            // Verify ambient PATH precedence is preserved so an alphabetically-earlier bin
            // (like `aaa-conda/bin`) later in ambient PATH never hijacks an earlier bin!
            let limit_order = BuilderReadLimit {
                copy_dir: tmp.path().join("copy"),
                scratch_tmp: tmp.path().join("scratch"),
                extra_ro_paths: vec![conda_py.clone(), fake_tool.clone()],
                extra_rw_paths: vec![],
                real_home: Some(home.clone()),
                real_repo_root: Some(repo.clone()),
                writable_copy: false,
                network_policy: NetworkPolicy::DenyAll,
                process_spawn_policy: ProcessSpawnPolicy::Allow,
                allowed_exec_paths: vec![],
                working_dir: None,
                codex_home: None,
                rustup_home: None,
                extra_env: vec![],
            };
            let ambient = env::join_paths([&fake_bin, &fake_conda.join("bin")]).unwrap();
            let ordered_path = build_safe_sandbox_path_with_ambient(&limit_order, Some(&ambient));
            let ordered: Vec<PathBuf> = env::split_paths(&ordered_path).collect();
            let fake_pos = ordered.iter().position(|p| p == &fake_bin).unwrap();
            let conda_pos = ordered
                .iter()
                .position(|p| p == &fake_conda.join("bin"))
                .unwrap();
            assert!(
                fake_pos < conda_pos,
                "sandbox PATH must preserve ambient precedence ({fake_bin:?} before {:?}): {ordered:?}",
                fake_conda.join("bin")
            );
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn linux_sandbox_executes_tool_next_to_empty_src_while_blocking_sibling_project() {
        if linux_landlock::probe_abi().is_none_or(|v| v < MIN_LANDLOCK_ABI) {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let copy = tmp.path().join("copy");
        let scratch = tmp.path().join("scratch");
        let home = tmp.path().join("home");
        let fake_prefix = tmp.path().join("usr-local-like");
        let fake_bin = fake_prefix.join("bin");
        let fake_src = fake_prefix.join("src");
        let sibling_proj = home.join("other-project");
        for d in [&copy, &scratch, &home, &fake_bin, &fake_src, &sibling_proj] {
            fs::create_dir_all(d).unwrap();
        }
        fs::create_dir_all(sibling_proj.join(".git")).unwrap();
        fs::create_dir_all(sibling_proj.join("prompts")).unwrap();
        let sibling_secret = sibling_proj.join("secret.txt");
        fs::write(&sibling_secret, "do-not-read").unwrap();

        let tool = fake_bin.join("check-tool");
        crate::test_executable::write_executable(
            &tool,
            format!(
                "#!/usr/bin/env python3\nimport os, pathlib\n\
                 print('TOOL_EXEC_OK')\n\
                 try:\n    pathlib.Path({secret:?}).read_text()\n    print('LEAKED_SIBLING')\n\
                 except (PermissionError, FileNotFoundError):\n    print('SIBLING_BLOCKED')\n",
                secret = sibling_secret.to_string_lossy(),
            ),
            0o755,
        );

        let limit = resolve_builder_read_limit(&copy, &scratch, Some(&tool), Some(&home), None);
        let safe_path = build_safe_sandbox_path(&limit);
        assert!(
            env::split_paths(&safe_path).any(|p| p == fake_bin),
            "builder tool dir next to empty src/ must be in safe PATH"
        );
        let mut cmd = prepare_builder_command(&tool.to_string_lossy(), &[], &limit).unwrap();
        let out = cmd.current_dir(&copy).output().unwrap();
        assert!(
            out.status.success(),
            "tool under usr-local-like/bin failed: stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.contains("TOOL_EXEC_OK"), "{stdout}");
        assert!(stdout.contains("SIBLING_BLOCKED"), "{stdout}");
        assert!(!stdout.contains("LEAKED_SIBLING"), "{stdout}");
    }

    #[test]
    fn door_sandbox_profile_denies_network_fork_and_outside_writes() {
        let tmp = tempfile::tempdir().unwrap();
        let worktree = tmp.path().join("proj");
        let scratch = tmp.path().join("scratch");
        let home = tmp.path().join("home");
        fs::create_dir_all(&worktree).unwrap();
        fs::create_dir_all(&scratch).unwrap();
        fs::create_dir_all(&home).unwrap();
        let fake_prog = worktree.join("pdd_door");
        fs::write(&fake_prog, "bin").unwrap();

        let limit = resolve_door_sandbox(&worktree, &scratch, &fake_prog, &[], Some(&home));
        assert!(!limit.writable_copy);
        assert_eq!(limit.network_policy, NetworkPolicy::DenyAll);
        assert_eq!(
            limit.process_spawn_policy,
            ProcessSpawnPolicy::DenyChildProcesses
        );
        assert_eq!(
            limit.working_dir.as_deref(),
            Some(limit.scratch_tmp.as_path())
        );

        let sb = render_builder_seatbelt_profile(&limit);
        assert!(sb.contains("(deny default)"));
        assert!(sb.contains("(deny network-inbound)"));
        assert!(sb.contains("(deny network-outbound)"));
        assert!(sb.contains("(deny network-bind)"));
        assert!(sb.contains("(deny process-fork)"));
        assert!(!sb.contains("(allow process-fork)"));
        assert!(!sb.contains("(allow process-exec)\n"));
        assert!(sb.contains("(deny process-exec\n  (literal \"/bin/sh\")"));

        let bwrap = build_bwrap_read_limit_args(&limit, "/bin/true", &[]);
        assert!(bwrap.iter().any(|a| a == "--unshare-net"));
        let scratch_bind_pos = bwrap
            .windows(2)
            .position(|w| w == ["--bind", &limit.scratch_tmp.to_string_lossy()])
            .expect("scratch bind present");
        let remount_tmp_pos = bwrap
            .windows(2)
            .position(|w| w == ["--remount-ro", "/tmp"])
            .expect("remount-ro /tmp present");
        assert!(
            remount_tmp_pos > scratch_bind_pos,
            "--remount-ro /tmp must follow --bind scratch_tmp: {bwrap:?}"
        );
        assert!(bwrap
            .windows(2)
            .any(|w| w == ["--chdir", &limit.scratch_tmp.to_string_lossy()]));
    }

    #[cfg(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ))]
    #[test]
    fn linux_door_seccomp_bpf_offsets_and_live_enforcement() {
        let bytes = linux_landlock::seccomp_net::serialize_deny_all_sockets_and_spawn_filter();
        assert_eq!(bytes.len() % 8, 0);
        assert!(!bytes.is_empty());

        // Live kernel check: prepare_door_command denies socket(), outside/project writes,
        // and subprocess spawning while allowing in-process threading + scratch writes!
        let tmp = tempfile::tempdir().unwrap();
        let worktree = tmp.path().join("proj");
        let scratch = tmp.path().join("scratch");
        let sibling = tmp.path().join("sibling");
        fs::create_dir_all(&worktree).unwrap();
        fs::create_dir_all(&scratch).unwrap();
        fs::create_dir_all(&sibling).unwrap();
        let outside_file = format!("/tmp/pdd-door-sb-unit-escape-{}", std::process::id());
        let _ = fs::remove_file(&outside_file);
        let sibling_file = sibling.join("escape.txt");
        let proj_file = worktree.join("tamper.txt");

        let py = find_in_path_safe("python3", None).expect("python3 on Linux CI");
        let limit = resolve_door_sandbox(&worktree, &scratch, &py, &[], None);
        let script = format!(
            "import json, os, socket, subprocess, threading\n\
             res = {{}}\n\
             # In-process thread must succeed (clone3 -> ENOSYS -> clone(CLONE_THREAD))\n\
             th_ok = []\n\
             t = threading.Thread(target=lambda: th_ok.append(1))\n\
             t.start(); t.join()\n\
             res['thread'] = len(th_ok) == 1\n\
             # Scratch write must succeed\n\
             open('scratch_ok.txt', 'w').write('ok')\n\
             res['scratch'] = open('scratch_ok.txt').read() == 'ok'\n\
             # Network socket must fail closed\n\
             try:\n\
                 socket.socket(socket.AF_INET, socket.SOCK_STREAM)\n\
                 res['net'] = 'ALLOWED'\n\
             except OSError as e:\n\
                 res['net'] = f'BLOCKED:{{e.errno}}'\n\
             # Outside /tmp write must fail closed\n\
             try:\n\
                 open({outside:?}, 'w').write('escape')\n\
                 res['outside'] = 'ALLOWED'\n\
             except OSError as e:\n\
                 res['outside'] = f'BLOCKED:{{e.errno}}'\n\
             # Sibling write must fail closed\n\
             try:\n\
                 open({sib:?}, 'w').write('escape')\n\
                 res['sibling'] = 'ALLOWED'\n\
             except OSError as e:\n\
                 res['sibling'] = f'BLOCKED:{{e.errno}}'\n\
             # Project write must fail closed\n\
             try:\n\
                 open({proj:?}, 'w').write('escape')\n\
                 res['proj'] = 'ALLOWED'\n\
             except OSError as e:\n\
                 res['proj'] = f'BLOCKED:{{e.errno}}'\n\
             # Subprocess spawn must fail closed\n\
             try:\n\
                 subprocess.run(['/bin/echo', 'hi'])\n\
                 res['spawn'] = 'ALLOWED'\n\
             except OSError as e:\n\
                 res['spawn'] = f'BLOCKED:{{e.errno}}'\n\
             print(json.dumps(res))\n",
            outside = outside_file,
            sib = sibling_file.to_string_lossy(),
            proj = proj_file.to_string_lossy(),
        );
        let env = std::collections::BTreeMap::from([(
            "PATH".into(),
            "/usr/local/bin:/usr/bin:/bin".into(),
        )]);
        let mut prepared = prepare_door_command(&py, &["-c".into(), script], &env, &limit).unwrap();
        let out = prepared.command.output().unwrap();
        assert!(
            out.status.success(),
            "linux door sandbox probe failed: stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let parsed: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(parsed["thread"], true, "{parsed}");
        assert_eq!(parsed["scratch"], true, "{parsed}");
        assert!(
            parsed["net"].as_str().unwrap().starts_with("BLOCKED:"),
            "{parsed}"
        );
        assert!(
            parsed["outside"].as_str().unwrap().starts_with("BLOCKED:"),
            "{parsed}"
        );
        assert!(
            parsed["sibling"].as_str().unwrap().starts_with("BLOCKED:"),
            "{parsed}"
        );
        assert!(
            parsed["proj"].as_str().unwrap().starts_with("BLOCKED:"),
            "{parsed}"
        );
        assert!(
            parsed["spawn"].as_str().unwrap().starts_with("BLOCKED:"),
            "{parsed}"
        );
        assert!(!Path::new(&outside_file).exists());
        assert!(!sibling_file.exists());
        assert!(!proj_file.exists());
    }
}
