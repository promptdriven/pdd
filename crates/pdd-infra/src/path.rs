use std::collections::BTreeMap;
use std::env;
use std::path::{Path, PathBuf};

const SECRET_DIRS: &[&str] = &["secrets", ".ssh", ".codex", ".terraform", ".aws"];
const SECRET_EXACT_NAMES: &[&str] = &[
    "auth.json",
    "credentials.json",
    "id_rsa",
    "id_ed25519",
    "id_ecdsa",
    "id_dsa",
    ".npmrc",
    ".netrc",
    ".git-credentials",
    ".pypirc",
];
const SECRET_EXTS: &[&str] = &[
    ".pem",
    ".key",
    ".p12",
    ".pfx",
    ".keystore",
    ".tfstate",
    ".tfvars",
];

pub fn is_canonical_repo_path(value: &str) -> bool {
    let trimmed = value.trim();
    if trimmed.is_empty() || value.len() > 1000 {
        return false;
    }
    if value.starts_with('/') || is_windows_drive_path(value) {
        return false;
    }
    if value.bytes().any(|b| b == b'\\' || b <= 0x1f || b == 0x7f) {
        return false;
    }
    !value.split('/').any(|part| {
        part.is_empty() || part == "." || part == ".." || part.eq_ignore_ascii_case(".git")
    })
}

fn is_windows_drive_path(value: &str) -> bool {
    let bytes = value.as_bytes();
    bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':'
}

pub fn normalize_posix_path(input: &str) -> String {
    let is_abs = input.starts_with('/');
    let mut stack: Vec<&str> = Vec::new();
    for seg in input.split('/') {
        if seg.is_empty() || seg == "." {
            continue;
        }
        if seg == ".." {
            if let Some(&last) = stack.last() {
                if last != ".." {
                    stack.pop();
                    continue;
                }
            }
            if !is_abs {
                stack.push("..");
            }
        } else {
            stack.push(seg);
        }
    }
    if is_abs {
        format!("/{}", stack.join("/"))
    } else if stack.is_empty() {
        ".".to_string()
    } else {
        stack.join("/")
    }
}

pub fn posix_dirname(path: &str) -> &str {
    match path.rfind('/') {
        None => ".",
        Some(0) => "/",
        Some(idx) => &path[..idx],
    }
}

pub fn posix_basename(path: &str) -> &str {
    let trimmed = path.trim_end_matches('/');
    match trimmed.rfind('/') {
        None => trimmed,
        Some(idx) => &trimmed[idx + 1..],
    }
}

pub fn join_posix(base_dir: &str, target: &str) -> String {
    if target.starts_with('/') {
        return normalize_posix_path(target);
    }
    if base_dir.is_empty() || base_dir == "." {
        normalize_posix_path(target)
    } else {
        normalize_posix_path(&format!("{base_dir}/{target}"))
    }
}

pub fn rel_posix(root: &Path, target: &Path) -> Option<String> {
    let rel = target.strip_prefix(root).ok()?;
    let mut parts = Vec::new();
    for comp in rel.components() {
        let s = comp.as_os_str().to_str()?;
        parts.push(s);
    }
    Some(parts.join("/"))
}

pub fn is_secret_path(file_path: &str) -> bool {
    let base = posix_basename(file_path);
    if base.starts_with(".env")
        || SECRET_EXACT_NAMES.contains(&base)
        || SECRET_EXTS
            .iter()
            .any(|ext| base.ends_with(ext) && base.len() > ext.len())
    {
        return true;
    }
    if file_path.split('/').any(|part| SECRET_DIRS.contains(&part)) {
        return true;
    }
    if file_path == ".docker/config.json" || file_path.ends_with("/.docker/config.json") {
        return true;
    }
    let lower = file_path.to_ascii_lowercase();
    lower == ".pdd/agents.json"
        || lower.ends_with("/.pdd/agents.json")
        || lower == ".config/pdd/agents.json"
        || lower.ends_with("/.config/pdd/agents.json")
}

pub fn is_blocked_secret_path(file_path: &str) -> bool {
    if is_secret_path(file_path) {
        return true;
    }
    let base_lower = posix_basename(file_path).to_ascii_lowercase();
    base_lower == ".env"
        || base_lower.starts_with(".env.")
        || base_lower == "credentials"
        || base_lower.starts_with("credentials.")
        || base_lower == ".aws-credentials"
}

fn has_installed_pdd_skill(root: &Path) -> bool {
    root.join("skills/pdd/SKILL.md").is_file()
}

fn non_empty_abs_env_path(env: &BTreeMap<String, String>, key: &str) -> Option<PathBuf> {
    env.get(key)
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .filter(|p| p.is_absolute())
}

fn resolve_home_from_env(env: &BTreeMap<String, String>) -> Option<PathBuf> {
    non_empty_abs_env_path(env, "HOME").or_else(|| dirs::home_dir().filter(|p| p.is_absolute()))
}

/// Resolve the PDD package or installed skill root without consulting `cwd` or compile-time
/// `CARGO_MANIFEST_DIR`. Checks:
/// 1. Explicit `PDD_PACKAGE_ROOT`
/// 2. Executable-adjacent / package-layout `skills/pdd/SKILL.md` (and `share/pdd/skills/pdd/SKILL.md`)
/// 3. User-installed skill roots (`~/.agents`, `$CLAUDE_CONFIG_DIR`/`~/.claude`, `~/.gemini/config`, `$CODEX_HOME`/`~/.codex`)
pub fn resolve_package_root_from(
    exe: Option<&Path>,
    env: &BTreeMap<String, String>,
) -> Option<PathBuf> {
    if let Some(explicit) = env
        .get("PDD_PACKAGE_ROOT")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return Some(PathBuf::from(explicit));
    }

    if let Some(exe_path) = exe {
        let canonical = std::fs::canonicalize(exe_path).unwrap_or_else(|_| exe_path.to_path_buf());
        let mut cur = canonical.parent();
        for _ in 0..3 {
            let Some(dir) = cur else { break };
            if has_installed_pdd_skill(dir) {
                return Some(dir.to_path_buf());
            }
            let share_root = dir.join("share/pdd");
            if has_installed_pdd_skill(&share_root) {
                return Some(share_root);
            }
            cur = dir.parent();
        }
    }

    let home = resolve_home_from_env(env);
    let mut user_roots = Vec::new();
    if let Some(ref h) = home {
        user_roots.push(h.join(".agents"));
    }
    if let Some(claude_dir) = non_empty_abs_env_path(env, "CLAUDE_CONFIG_DIR") {
        user_roots.push(claude_dir);
    } else if let Some(ref h) = home {
        user_roots.push(h.join(".claude"));
    }
    if let Some(ref h) = home {
        user_roots.push(h.join(".gemini/config"));
    }
    if let Some(codex_home) = non_empty_abs_env_path(env, "CODEX_HOME") {
        user_roots.push(codex_home);
    } else if let Some(ref h) = home {
        user_roots.push(h.join(".codex"));
    }

    user_roots
        .into_iter()
        .find(|candidate| has_installed_pdd_skill(candidate))
}

/// Resolve the PDD package or installed skill root, falling back cleanly to `~/.agents`
/// (never `cwd` and never compile-time `CARGO_MANIFEST_DIR`).
pub fn resolve_package_root_with_fallback(
    exe: Option<&Path>,
    env: &BTreeMap<String, String>,
) -> PathBuf {
    if let Some(found) = resolve_package_root_from(exe, env) {
        return found;
    }
    if let Some(home) = resolve_home_from_env(env) {
        return home.join(".agents");
    }
    if let Some(dir) = exe.and_then(Path::parent) {
        return dir.to_path_buf();
    }
    PathBuf::from("/usr/local/share/pdd")
}

pub fn resolve_package_root() -> PathBuf {
    let exe = env::current_exe().ok();
    let env_map: BTreeMap<String, String> = env::vars().collect();
    resolve_package_root_with_fallback(exe.as_deref(), &env_map)
}

/// Strip the Windows verbatim prefix (`\\?\`) that `fs::canonicalize` returns.
///
/// Node.js cannot load a verbatim path as its entry script (it reads
/// `\\?\C:\dir\file.mjs` as drive `C:`), and people compare path text, so pass
/// child processes and display the ordinary native spelling. Verbatim UNC paths
/// (`\\?\UNC\server\share`) become `\\server\share`. Other platforms are unchanged.
pub fn native_path(path: &Path) -> PathBuf {
    if cfg!(windows) {
        let text = path.as_os_str().to_string_lossy();
        if let Some(rest) = text.strip_prefix(r"\\?\UNC\") {
            return PathBuf::from(format!(r"\\{rest}"));
        }
        if let Some(rest) = text.strip_prefix(r"\\?\") {
            return PathBuf::from(rest);
        }
    }
    path.to_path_buf()
}

pub fn sanitize_one_line(text: &str, max_len: usize) -> String {
    let cleaned: String = text
        .chars()
        .map(|ch| {
            let code = ch as u32;
            if code <= 0x1f || (0x7f..=0x9f).contains(&code) {
                ' '
            } else {
                ch
            }
        })
        .collect();
    cleaned.chars().take(max_len).collect()
}

pub fn display_path(file_path: &str, home: Option<&str>) -> String {
    let Some(h) = home else {
        return file_path.to_string();
    };
    let norm_home = h.trim_end_matches(['/', '\\']);
    if norm_home.is_empty() {
        return file_path.to_string();
    }
    if file_path == norm_home {
        return "~".to_string();
    }
    if let Some(rest) = file_path.strip_prefix(norm_home) {
        if rest.starts_with('/') || rest.starts_with('\\') {
            return format!("~{rest}");
        }
    }
    file_path.to_string()
}

#[cfg(test)]
mod native_path_tests {
    use super::*;

    #[test]
    fn ordinary_paths_are_unchanged() {
        assert_eq!(
            native_path(Path::new("relative/dir/file.rs")),
            PathBuf::from("relative/dir/file.rs")
        );
    }

    #[cfg(windows)]
    #[test]
    fn verbatim_and_verbatim_unc_prefixes_are_stripped() {
        assert_eq!(
            native_path(Path::new(r"\\?\C:\dir\file.mjs")),
            PathBuf::from(r"C:\dir\file.mjs")
        );
        assert_eq!(
            native_path(Path::new(r"\\?\UNC\server\share\file")),
            PathBuf::from(r"\\server\share\file")
        );
    }
}
