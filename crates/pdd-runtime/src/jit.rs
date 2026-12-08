// Prompt: prompts/cli/client-jit-cli.prompt.md

//! Opt-in Client JIT bridge: Node.js 22+ preflight, `runtime-jit/bridge.mjs` location, and a
//! redacting subprocess runner. No other `pdd` command reaches this module.

use crate::client::auth::{resolve_runtime_state_dir, runtime_origin, sha256_hex};
use pdd_infra::git::git_root;
use pdd_infra::redact::{redact_json_value, redact_secrets};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

pub const MIN_NODE_MAJOR: u64 = 22;
pub const NODE_REQUIRED_MESSAGE: &str =
    "Client JIT requires Node.js 22+ (regular pdd commands do not need Node).";
pub const BRIDGE_PATH_ENV: &str = "PDD_JIT_BRIDGE_PATH";
pub const BRIDGE_RELATIVE_PATH: &str = "runtime-jit/bridge.mjs";
pub const BRIDGE_OVERRIDE_MISSING_MESSAGE: &str = "PDD_JIT_BRIDGE_PATH does not name a file.";
pub const BRIDGE_NOT_FOUND_MESSAGE: &str =
    "Client JIT host not found. Install @promptdriven/pdd from npm or set PDD_JIT_BRIDGE_PATH.";
const EXE_ANCESTOR_LEVELS: usize = 5;
const NODE_VERSION_TIMEOUT: Duration = Duration::from_secs(10);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum JitCommand {
    Status,
    Compile,
    Invalidate,
    Test,
}

impl JitCommand {
    pub fn as_str(self) -> &'static str {
        match self {
            JitCommand::Status => "status",
            JitCommand::Compile => "compile",
            JitCommand::Invalidate => "invalidate",
            JitCommand::Test => "test",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JitRequest {
    pub command: JitCommand,
    /// Arguments after the bridge word, passed verbatim.
    pub args: Vec<String>,
    pub json: bool,
}

pub struct JitRunOptions<'a> {
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub package_root: Option<&'a Path>,
    pub current_exe: Option<&'a Path>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NodeCheck {
    Supported { path: PathBuf, version: String },
    Missing,
    TooOld { version: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BridgeLocation {
    Found(PathBuf),
    OverrideMissing,
    NotFound,
}

/// Parse `v22.14.0` or `22.14.0` (surrounding whitespace allowed).
pub fn parse_node_version(text: &str) -> Option<(u64, u64, u64)> {
    let raw = text.trim();
    let raw = raw.strip_prefix('v').unwrap_or(raw);
    let mut parts = raw.split('.');
    let mut next = || -> Option<u64> {
        let p = parts.next()?;
        if p.is_empty() || !p.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        p.parse().ok()
    };
    let version = (next()?, next()?, next()?);
    if parts.next().is_some() {
        return None;
    }
    Some(version)
}

pub fn node_version_supported(text: &str) -> bool {
    parse_node_version(text).is_some_and(|(major, _, _)| major >= MIN_NODE_MAJOR)
}

fn is_executable_file(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

/// Walk the absolute entries of the caller's `PATH` in order, without a shell.
pub fn find_node(env: &BTreeMap<String, String>) -> Option<PathBuf> {
    let path_var = env.get("PATH")?;
    let names: &[&str] = if cfg!(windows) {
        &["node.exe", "node"]
    } else {
        &["node"]
    };
    for dir in std::env::split_paths(path_var) {
        if !dir.is_absolute() {
            continue;
        }
        for name in names {
            let candidate = dir.join(name);
            if is_executable_file(&candidate) {
                return Some(candidate);
            }
        }
    }
    None
}

fn node_version_output(node: &Path, env: &BTreeMap<String, String>) -> Option<String> {
    let mut child = Command::new(node)
        .arg("--version")
        .env_clear()
        .envs(env)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .ok()?;
    let started = Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(status)) if status.success() => break,
            Ok(Some(_)) => return None,
            Ok(None) if started.elapsed() < NODE_VERSION_TIMEOUT => {
                thread::sleep(Duration::from_millis(10));
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return None;
            }
        }
    }
    let mut out = String::new();
    child.stdout.take()?.read_to_string(&mut out).ok()?;
    Some(out.trim().to_string())
}

pub fn check_node(env: &BTreeMap<String, String>) -> NodeCheck {
    let Some(path) = find_node(env) else {
        return NodeCheck::Missing;
    };
    let Some(version) = node_version_output(&path, env) else {
        return NodeCheck::Missing;
    };
    if node_version_supported(&version) {
        NodeCheck::Supported { path, version }
    } else {
        NodeCheck::TooOld { version }
    }
}

/// Locate `runtime-jit/bridge.mjs`. The working repository is never searched.
pub fn locate_bridge(
    env: &BTreeMap<String, String>,
    cwd: &Path,
    package_root: Option<&Path>,
    current_exe: Option<&Path>,
) -> BridgeLocation {
    if let Some(raw) = env
        .get(BRIDGE_PATH_ENV)
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        let path = PathBuf::from(raw);
        let path = if path.is_absolute() {
            path
        } else {
            cwd.join(path)
        };
        return if path.is_file() {
            BridgeLocation::Found(path)
        } else {
            BridgeLocation::OverrideMissing
        };
    }
    if let Some(root) = package_root {
        let candidate = root.join(BRIDGE_RELATIVE_PATH);
        if candidate.is_file() {
            return BridgeLocation::Found(candidate);
        }
    }
    if let Some(exe) = current_exe {
        let exe = fs::canonicalize(exe).unwrap_or_else(|_| exe.to_path_buf());
        for dir in exe.ancestors().skip(1).take(EXE_ANCESTOR_LEVELS) {
            let candidate = dir.join(BRIDGE_RELATIVE_PATH);
            if candidate.is_file() {
                return BridgeLocation::Found(candidate);
            }
        }
    }
    BridgeLocation::NotFound
}

/// The repository root: the canonical Git root of `cwd`, else the canonical `cwd`.
pub fn workspace_root(cwd: &Path) -> PathBuf {
    git_root(cwd).unwrap_or_else(|| fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf()))
}

/// `repo-` + 16 hex of SHA-256 of the root path text: the bridge's own `workspaceFor(root)`.
fn workspace_id_for_text(root_text: &str) -> String {
    let text = root_text.strip_prefix(r"\\?\").unwrap_or(root_text);
    format!("repo-{}", &sha256_hex(text.as_bytes())[..16])
}

/// The inventory workspace ID of `root`. It is never a path.
pub fn workspace_id_for(root: &Path) -> String {
    let real = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    workspace_id_for_text(&real.to_string_lossy())
}

fn write_err(text: &str) {
    let mut err = io::stderr().lock();
    let _ = err.write_all(text.as_bytes());
    let _ = err.flush();
}

/// Forward a stream line by line through the text redactor.
fn forward_lines<R: Read, W: Write>(reader: R, mut writer: W) {
    let mut reader = BufReader::new(reader);
    let mut buf = Vec::new();
    loop {
        buf.clear();
        match reader.read_until(b'\n', &mut buf) {
            Ok(0) | Err(_) => break,
            Ok(_) => {
                let line = redact_secrets(&String::from_utf8_lossy(&buf), &[]);
                if writer
                    .write_all(line.as_bytes())
                    .and_then(|()| writer.flush())
                    .is_err()
                {
                    // Keep draining so the child never blocks on a full pipe.
                    let _ = io::copy(&mut reader, &mut io::sink());
                    break;
                }
            }
        }
    }
}

/// Redact a whole `--json` stdout. Valid JSON that needs no redaction is kept byte for byte.
pub fn redact_json_stdout(raw: &[u8]) -> Vec<u8> {
    let text = String::from_utf8_lossy(raw);
    match serde_json::from_str::<Value>(&text) {
        Ok(doc) => {
            let redacted = redact_json_value(&doc, &[]);
            if redacted == doc {
                raw.to_vec()
            } else {
                let mut out = serde_json::to_string_pretty(&redacted).unwrap_or_default();
                out.push('\n');
                out.into_bytes()
            }
        }
        Err(_) => redact_secrets(&text, &[]).into_bytes(),
    }
}

/// Run one Client JIT request through `node <bridge.mjs> <command> [args...]`.
pub fn run_jit(req: &JitRequest, opts: &JitRunOptions<'_>) -> i32 {
    let node = match check_node(opts.env) {
        NodeCheck::Supported { path, .. } => path,
        NodeCheck::Missing | NodeCheck::TooOld { .. } => {
            write_err(&format!("{NODE_REQUIRED_MESSAGE}\n"));
            return 2;
        }
    };
    let bridge = match locate_bridge(opts.env, opts.cwd, opts.package_root, opts.current_exe) {
        BridgeLocation::Found(path) => path,
        BridgeLocation::OverrideMissing => {
            write_err(&format!("{BRIDGE_OVERRIDE_MISSING_MESSAGE}\n"));
            return 2;
        }
        BridgeLocation::NotFound => {
            write_err(&format!("{BRIDGE_NOT_FOUND_MESSAGE}\n"));
            return 2;
        }
    };
    let state_dir = match resolve_runtime_state_dir(opts.env, Some(opts.cwd), true, true) {
        Ok(dir) => dir,
        Err((code, msg)) => {
            write_err(&format!("{}\n", redact_secrets(&msg, &[])));
            return code;
        }
    };
    let runtime_url = match runtime_origin(opts.env) {
        Ok(origin) => origin,
        Err(msg) => {
            write_err(&format!("{}\n", redact_secrets(&msg, &[])));
            return 2;
        }
    };

    let root = workspace_root(opts.cwd);
    let spawned = Command::new(&node)
        .arg(&bridge)
        .arg(req.command.as_str())
        .arg("--root")
        .arg(&root)
        .args(&req.args)
        .env_clear()
        .envs(opts.env)
        .env("PDD_STATE_DIR", &state_dir)
        .env("PDD_RUNTIME_URL", &runtime_url)
        .env("PDD_JIT_ROOT", &root)
        .env("PDD_JIT_WORKSPACE", workspace_id_for(&root))
        .current_dir(opts.cwd)
        .stdin(Stdio::inherit())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn();
    let mut child = match spawned {
        Ok(child) => child,
        Err(err) => {
            write_err(&format!(
                "Could not start the Client JIT host: {}\n",
                redact_secrets(&err.to_string(), &[])
            ));
            return 2;
        }
    };

    let stderr = child.stderr.take().expect("piped stderr");
    let stderr_thread = thread::spawn(move || forward_lines(stderr, io::stderr()));
    let stdout = child.stdout.take().expect("piped stdout");
    let json = req.json;
    let stdout_thread = thread::spawn(move || {
        if json {
            let mut raw = Vec::new();
            let mut reader = stdout;
            let _ = reader.read_to_end(&mut raw);
            let out = redact_json_stdout(&raw);
            let mut w = io::stdout().lock();
            let _ = w.write_all(&out);
            let _ = w.flush();
        } else {
            forward_lines(stdout, io::stdout());
        }
    });

    let status = child.wait();
    let _ = stdout_thread.join();
    let _ = stderr_thread.join();
    match status {
        Ok(status) => status.code().unwrap_or(1),
        Err(_) => 1,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn node_versions() {
        assert_eq!(parse_node_version("v22.14.0\n"), Some((22, 14, 0)));
        assert_eq!(parse_node_version("22.0.0"), Some((22, 0, 0)));
        assert!(node_version_supported("v22.14.0"));
        assert!(node_version_supported("v24.1.3"));
        assert!(!node_version_supported("v18.0.0"));
        assert!(!node_version_supported("v21.99.99"));
        for bad in [
            "",
            "v",
            "v22",
            "v22.1",
            "v22.1.0-rc.1",
            "node v22.1.0",
            "vX.1.0",
            "v22..0",
        ] {
            assert_eq!(parse_node_version(bad), None, "{bad:?}");
            assert!(!node_version_supported(bad), "{bad:?}");
        }
    }

    #[test]
    fn missing_node_is_reported_as_missing() {
        let empty = tempdir().unwrap();
        let mut env = BTreeMap::new();
        env.insert("PATH".to_string(), empty.path().display().to_string());
        assert_eq!(find_node(&env), None);
        assert_eq!(check_node(&env), NodeCheck::Missing);
        assert_eq!(check_node(&BTreeMap::new()), NodeCheck::Missing);
    }

    #[cfg(unix)]
    fn fake_node(dir: &Path, version: &str) {
        use std::os::unix::fs::PermissionsExt;
        let path = dir.join("node");
        fs::write(&path, format!("#!/bin/sh\necho {version}\n")).unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn node_check_reads_version_from_path() {
        let old = tempdir().unwrap();
        fake_node(old.path(), "v18.0.0");
        let new = tempdir().unwrap();
        fake_node(new.path(), "v22.14.0");
        let mut env = BTreeMap::new();
        env.insert("PATH".to_string(), old.path().display().to_string());
        assert_eq!(
            check_node(&env),
            NodeCheck::TooOld {
                version: "v18.0.0".to_string()
            }
        );
        // Relative PATH entries are skipped; the first absolute match wins.
        let joined =
            std::env::join_paths(["relative/bin".as_ref(), new.path(), old.path()]).unwrap();
        env.insert("PATH".to_string(), joined.to_string_lossy().into_owned());
        match check_node(&env) {
            NodeCheck::Supported { path, version } => {
                assert_eq!(version, "v22.14.0");
                assert_eq!(path, new.path().join("node"));
            }
            other => panic!("unexpected {other:?}"),
        }
    }

    #[test]
    fn bridge_location_order() {
        let cwd = tempdir().unwrap();
        let pkg = tempdir().unwrap();
        let checkout = tempdir().unwrap();
        let exe = checkout.path().join("target/debug/pdd");
        fs::create_dir_all(exe.parent().unwrap()).unwrap();
        fs::write(&exe, "").unwrap();
        let env = BTreeMap::new();

        assert_eq!(
            locate_bridge(&env, cwd.path(), Some(pkg.path()), Some(&exe)),
            BridgeLocation::NotFound
        );

        // The working repository is never searched.
        fs::create_dir_all(cwd.path().join("runtime-jit")).unwrap();
        fs::write(cwd.path().join(BRIDGE_RELATIVE_PATH), "").unwrap();
        assert_eq!(
            locate_bridge(&env, cwd.path(), None, None),
            BridgeLocation::NotFound
        );

        // Executable ancestors (source checkout target/debug/pdd).
        fs::create_dir_all(checkout.path().join("runtime-jit")).unwrap();
        fs::write(checkout.path().join(BRIDGE_RELATIVE_PATH), "").unwrap();
        let found = locate_bridge(&env, cwd.path(), Some(pkg.path()), Some(&exe));
        let expected = fs::canonicalize(checkout.path())
            .unwrap()
            .join(BRIDGE_RELATIVE_PATH);
        assert_eq!(found, BridgeLocation::Found(expected));

        // Package root wins over executable ancestors.
        fs::create_dir_all(pkg.path().join("runtime-jit")).unwrap();
        fs::write(pkg.path().join(BRIDGE_RELATIVE_PATH), "").unwrap();
        assert_eq!(
            locate_bridge(&env, cwd.path(), Some(pkg.path()), Some(&exe)),
            BridgeLocation::Found(pkg.path().join(BRIDGE_RELATIVE_PATH))
        );

        // The override wins and alone decides; relative values resolve against cwd.
        let mut env = BTreeMap::new();
        env.insert(
            BRIDGE_PATH_ENV.to_string(),
            BRIDGE_RELATIVE_PATH.to_string(),
        );
        assert_eq!(
            locate_bridge(&env, cwd.path(), Some(pkg.path()), Some(&exe)),
            BridgeLocation::Found(cwd.path().join(BRIDGE_RELATIVE_PATH))
        );
        env.insert(
            BRIDGE_PATH_ENV.to_string(),
            "missing/bridge.mjs".to_string(),
        );
        assert_eq!(
            locate_bridge(&env, cwd.path(), Some(pkg.path()), Some(&exe)),
            BridgeLocation::OverrideMissing
        );
        env.insert(BRIDGE_PATH_ENV.to_string(), "   ".to_string());
        assert_eq!(
            locate_bridge(&env, cwd.path(), Some(pkg.path()), Some(&exe)),
            BridgeLocation::Found(pkg.path().join(BRIDGE_RELATIVE_PATH))
        );
    }

    // Contract with runtime-jit/bridge.mjs: PDD_JIT_WORKSPACE is a `repo-<16 hex>` ID, never a
    // path. A path there made every real compile fail with "Invalid client JIT compilation spec".
    #[test]
    fn workspace_id_is_never_a_path_and_matches_the_bridge() {
        // Known answer from Node: sha256('/repo').slice(0, 16).
        assert_eq!(workspace_id_for_text("/repo"), "repo-816fc349d3faebf8");
        assert_eq!(
            workspace_id_for_text(r"\\?\/repo"),
            workspace_id_for_text("/repo")
        );
        let dir = tempdir().unwrap();
        let id = workspace_id_for(dir.path());
        let hex = id.strip_prefix("repo-").expect("repo- prefix");
        assert_eq!(hex.len(), 16);
        assert!(hex
            .bytes()
            .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()));
        assert!(!id.contains('/') && !id.contains('\\'), "{id}");
        let real = fs::canonicalize(dir.path()).unwrap();
        assert_eq!(
            id,
            format!(
                "repo-{}",
                &sha256_hex(real.to_string_lossy().as_bytes())[..16]
            )
        );
    }

    #[test]
    fn workspace_root_is_the_git_root_from_a_subfolder() {
        let dir = tempdir().unwrap();
        let repo = fs::canonicalize(dir.path()).unwrap();
        assert!(Command::new("git")
            .args(["init", "-q"])
            .current_dir(&repo)
            .status()
            .unwrap()
            .success());
        let sub = repo.join("prompts/nested");
        fs::create_dir_all(&sub).unwrap();
        assert_eq!(workspace_root(&sub), repo);
        assert_eq!(
            workspace_id_for(&workspace_root(&sub)),
            workspace_id_for(&repo)
        );
        // Outside Git: the canonical working directory.
        let plain = tempdir().unwrap();
        let plain_real = fs::canonicalize(plain.path()).unwrap();
        if git_root(&plain_real).is_none() {
            assert_eq!(workspace_root(plain.path()), plain_real);
        }
    }

    #[test]
    fn json_stdout_is_kept_verbatim_unless_redacted() {
        let clean = b"{\"compiled_percent\":50,\"cached\":2}\n";
        assert_eq!(redact_json_stdout(clean), clean.to_vec());
        let secret = b"{\"token\":\"ghp_abcdefghijklmnopqrstuvwxyz0123\"}";
        let out = String::from_utf8(redact_json_stdout(secret)).unwrap();
        let doc: Value = serde_json::from_str(&out).unwrap();
        assert!(!out.contains("ghp_abcdefghijklmnopqrstuvwxyz0123"));
        assert!(doc.get("token").is_some());
        let text = String::from_utf8(redact_json_stdout(
            b"not json ghp_abcdefghijklmnopqrstuvwxyz0123",
        ))
        .unwrap();
        assert!(!text.contains("ghp_abcdefghijklmnopqrstuvwxyz0123"));
    }
}
