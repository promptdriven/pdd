// Prompt: prompts/cli/install-kind.prompt.md

use pdd_infra::fs_safe::{current_uid, read_json_object_quiet};
use pdd_infra::subprocess::{is_executable_file, lookup_path_env};
use regex::Regex;
use std::collections::BTreeMap;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

pub fn is_native_binary_magic(magic: &[u8; 4]) -> bool {
    matches!(
        magic,
        // Linux / BSD ELF
        [0x7f, b'E', b'L', b'F']
        // Mach-O 32-bit / 64-bit (big & little endian)
        | [0xfe, 0xed, 0xfa, 0xce]
        | [0xce, 0xfa, 0xed, 0xfe]
        | [0xfe, 0xed, 0xfa, 0xcf]
        | [0xcf, 0xfa, 0xed, 0xfe]
        // Mach-O Universal / Fat binary
        | [0xca, 0xfe, 0xba, 0xbe]
        | [0xbe, 0xba, 0xfe, 0xca]
        | [0xca, 0xfe, 0xba, 0xbf]
        | [0xbf, 0xba, 0xfe, 0xca]
    ) || (magic[0] == b'M' && magic[1] == b'Z')
}

/// Check whether `path` resolves to a regular compiled native executable (ELF, Mach-O, or PE),
/// distinguishing standalone Rust binaries from Node.js `.mjs` or shell scripts.
pub fn is_native_binary(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    let Ok(mut file) = fs::File::open(path) else {
        return false;
    };
    let mut magic = [0u8; 4];
    if file.read_exact(&mut magic).is_err() {
        return false;
    }
    is_native_binary_magic(&magic)
}

/// Detect a native compiled `pdd` executable inside `package_root` (either directly as
/// `<dir>/pdd` for standalone installs or `<dir>/bin/pdd` / `package.json` bin entry).
pub fn detect_native_pdd_binary(package_root: &Path) -> Option<PathBuf> {
    let real_root = canonical_dir(package_root);
    for rel in ["pdd", "pdd.exe", "bin/pdd", "bin/pdd.exe"] {
        let cand = real_root.join(rel);
        if is_native_binary(&cand) {
            return Some(cand);
        }
    }
    if let Some(entry) = resolve_installed_bin_entry(&real_root) {
        if is_native_binary(&entry) {
            return Some(entry);
        }
    }
    None
}

pub fn quote_shell_arg(text: &str) -> String {
    format!("'{}'", text.replace('\'', "'\\''"))
}

pub(crate) fn canonical_dir(folder: &Path) -> PathBuf {
    fs::canonicalize(folder).unwrap_or_else(|_| folder.to_path_buf())
}

pub(crate) fn norm_path(value: &str) -> String {
    let s = value.replace('\\', "/");
    s.trim_end_matches('/').to_string()
}

fn resolve_volta_npm_bin_for_platform(volta_home: &Path, is_windows: bool) -> PathBuf {
    let bin_dir = volta_home.join("bin");
    if !is_windows {
        return bin_dir.join("npm");
    }
    let exe = bin_dir.join("npm.exe");
    if exe.is_file() {
        return exe;
    }
    let cmd = bin_dir.join("npm.cmd");
    if cmd.is_file() {
        return cmd;
    }
    exe
}

pub fn resolve_volta_npm_bin(volta_home: &Path) -> PathBuf {
    resolve_volta_npm_bin_for_platform(volta_home, cfg!(windows))
}

fn resolve_npm_command_for_platform(env: &BTreeMap<String, String>, is_windows: bool) -> String {
    if !is_windows {
        return "npm".to_string();
    }
    if let Some(path_val) = lookup_path_env(env).filter(|s| !s.is_empty()) {
        for dir in std::env::split_paths(path_val) {
            if dir.as_os_str().is_empty() {
                continue;
            }
            for name in ["npm.cmd", "npm.exe"] {
                let cand = dir.join(name);
                let ok = if cfg!(windows) {
                    is_executable_file(&cand)
                } else {
                    cand.is_file()
                };
                if ok {
                    return cand.to_string_lossy().into_owned();
                }
            }
        }
    }
    "npm.cmd".to_string()
}

/// Refuse package-manager or build-checkout paths (Homebrew Cellar, Cargo `~/.cargo/bin`,
/// and Rust checkout `target/` outputs) before classifying an executable as self-updatable
/// `"native-binary"`.
pub(crate) fn classify_non_self_updatable_native_bin(
    bin_path: &Path,
    real_bin: &Path,
) -> Option<InstallClassification> {
    static TARGET_PROFILE_RE: OnceLock<Regex> = OnceLock::new();
    let norm_bin_lower = norm_path(&bin_path.to_string_lossy()).to_ascii_lowercase();
    let norm_real_lower = norm_path(&real_bin.to_string_lossy()).to_ascii_lowercase();
    let real_parent = real_bin
        .parent()
        .map(Path::to_path_buf)
        .unwrap_or_else(|| real_bin.to_path_buf());

    if norm_bin_lower.contains("/cellar/") || norm_real_lower.contains("/cellar/") {
        return Some(InstallClassification {
            kind: "homebrew".to_string(),
            prefix: None,
            volta_home: None,
            npm_bin: None,
            package_name: None,
            is_legacy_unscoped: false,
            real_package_root: Some(real_parent),
            hint: Some("brew upgrade pdd".to_string()),
        });
    }

    if norm_bin_lower.contains("/.cargo/bin/")
        || norm_bin_lower.ends_with("/.cargo/bin")
        || norm_real_lower.contains("/.cargo/bin/")
        || norm_real_lower.ends_with("/.cargo/bin")
    {
        return Some(InstallClassification {
            kind: "cargo".to_string(),
            prefix: None,
            volta_home: None,
            npm_bin: None,
            package_name: None,
            is_legacy_unscoped: false,
            real_package_root: Some(real_parent),
            hint: Some("cargo install --force pdd-cli".to_string()),
        });
    }

    let checkout_target_root = |p: &Path| -> Option<PathBuf> {
        for anc in p.ancestors() {
            if anc
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.eq_ignore_ascii_case("target"))
            {
                if let Some(repo) = anc.parent() {
                    if repo.join(".git").exists() || repo.join("Cargo.toml").is_file() {
                        return Some(repo.to_path_buf());
                    }
                }
            }
        }
        None
    };
    if let Some(checkout_root) =
        checkout_target_root(real_bin).or_else(|| checkout_target_root(bin_path))
    {
        return Some(InstallClassification {
            kind: "git-checkout".to_string(),
            prefix: None,
            volta_home: None,
            npm_bin: None,
            package_name: None,
            is_legacy_unscoped: false,
            real_package_root: Some(checkout_root),
            hint: Some("git pull && cargo build --release".to_string()),
        });
    }

    let target_profile_re = TARGET_PROFILE_RE.get_or_init(|| {
        Regex::new(r"(?i)/target/(?:[^/]+/)?(?:debug|release|deps)(?:/|$)").expect("valid regex")
    });
    if target_profile_re.is_match(&norm_bin_lower) || target_profile_re.is_match(&norm_real_lower) {
        return Some(InstallClassification {
            kind: "git-checkout".to_string(),
            prefix: None,
            volta_home: None,
            npm_bin: None,
            package_name: None,
            is_legacy_unscoped: false,
            real_package_root: Some(real_parent),
            hint: Some("git pull && cargo build --release".to_string()),
        });
    }

    None
}

pub fn scrub_volta_env(
    env: &BTreeMap<String, String>,
    volta_home: Option<&Path>,
) -> BTreeMap<String, String> {
    let mut cleaned = BTreeMap::new();
    for (k, v) in env {
        if k == "_VOLTA_TOOL_RECURSION"
            || k == "VOLTA_UNSAFE_GLOBAL"
            || k.eq_ignore_ascii_case("npm_config_prefix")
        {
            continue;
        }
        cleaned.insert(k.clone(), v.clone());
    }
    if let Some(vh) = volta_home {
        let s = vh.to_string_lossy();
        if !s.is_empty() {
            cleaned.insert("VOLTA_HOME".to_string(), s.into_owned());
        }
    }
    cleaned
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstallClassification {
    pub kind: String,
    pub prefix: Option<PathBuf>,
    pub volta_home: Option<PathBuf>,
    pub npm_bin: Option<PathBuf>,
    pub package_name: Option<String>,
    pub is_legacy_unscoped: bool,
    pub real_package_root: Option<PathBuf>,
    pub hint: Option<String>,
}

pub(crate) struct PythonUpgrade {
    pub program: &'static str,
    pub args: &'static [&'static str],
    pub hint: &'static str,
    pub store_var: &'static str,
}

const UV_UPGRADE: PythonUpgrade = PythonUpgrade {
    program: "uv",
    args: &["tool", "upgrade", "pdd-cli"],
    hint: "uv tool upgrade pdd-cli",
    store_var: "UV_TOOL_DIR",
};
const PIPX_UPGRADE: PythonUpgrade = PythonUpgrade {
    program: "pipx",
    args: &["upgrade", "pdd-cli"],
    hint: "pipx upgrade pdd-cli",
    store_var: "PIPX_HOME",
};

impl PythonUpgrade {
    pub fn store<'a>(&self, venv: &'a Path) -> Option<&'a Path> {
        let parent = venv.parent()?;
        if self.program == "pipx" {
            parent.parent()
        } else {
            Some(parent)
        }
    }
}

impl InstallClassification {
    fn invalid(real: Option<PathBuf>) -> Self {
        Self {
            kind: "invalid".to_string(),
            prefix: None,
            volta_home: None,
            npm_bin: None,
            package_name: None,
            is_legacy_unscoped: false,
            real_package_root: real,
            hint: None,
        }
    }

    pub(crate) fn python_upgrade(&self) -> Option<(&'static PythonUpgrade, &Path)> {
        if self.kind != "pypi" {
            return None;
        }
        let tool = match self.hint.as_deref()? {
            hint if hint == UV_UPGRADE.hint => &UV_UPGRADE,
            hint if hint == PIPX_UPGRADE.hint => &PIPX_UPGRADE,
            _ => return None,
        };
        Some((tool, self.prefix.as_deref()?))
    }
}

/// The update command for a Python install (for example `uv tool upgrade pdd-cli`).
/// Returns `None` for other install kinds, where `pdd update` applies.
pub fn python_update_command(
    package_root: Option<&Path>,
    env: &BTreeMap<String, String>,
) -> Option<String> {
    package_root
        .map(|root| classify_install_kind(root, env, None))
        .filter(|install| install.kind == "pypi")
        .and_then(|install| install.hint)
}

pub type PathOwnerUidFn<'a> = &'a dyn Fn(&Path, &fs::Metadata) -> u32;

pub fn classify_install_kind(
    package_root: &Path,
    env: &BTreeMap<String, String>,
    uid_override: Option<Option<u32>>,
) -> InstallClassification {
    classify_install_kind_with_owner_uid(package_root, env, uid_override, None)
}

pub fn classify_install_kind_with_owner_uid(
    package_root: &Path,
    env: &BTreeMap<String, String>,
    uid_override: Option<Option<u32>>,
    owner_uid_override: Option<PathOwnerUidFn<'_>>,
) -> InstallClassification {
    static PYPI_RE: OnceLock<Regex> = OnceLock::new();
    static PNPM_RE: OnceLock<Regex> = OnceLock::new();
    static NPX_RE: OnceLock<Regex> = OnceLock::new();
    static VOLTA_RE: OnceLock<Regex> = OnceLock::new();
    static NM_RE: OnceLock<Regex> = OnceLock::new();

    if package_root.as_os_str().is_empty() {
        return InstallClassification::invalid(None);
    }
    let Ok(real) = fs::canonicalize(package_root) else {
        return InstallClassification::invalid(None);
    };
    let Ok(info) = fs::metadata(&real) else {
        return InstallClassification::invalid(None);
    };
    if !info.is_dir() {
        return InstallClassification::invalid(None);
    }

    let uid = uid_override.unwrap_or_else(|| Some(current_uid()));
    let owner_uid = |path: &Path, meta: &fs::Metadata| match owner_uid_override {
        Some(f) => f(path, meta),
        None => metadata_uid(meta),
    };
    let real_str = real.to_string_lossy().into_owned();
    let norm = norm_path(&real_str);

    if real.join(".git").exists() {
        return InstallClassification {
            kind: "git-checkout".to_string(),
            prefix: None,
            volta_home: None,
            npm_bin: None,
            package_name: None,
            is_legacy_unscoped: false,
            real_package_root: Some(real),
            hint: Some("git pull && npm install".to_string()),
        };
    }

    let pypi_re = PYPI_RE.get_or_init(|| {
        Regex::new(r"(?:^|/)(?:site-packages|dist-packages)/(?:pdd|pdd_cli|pdd-cli)(?:/|$)")
            .expect("valid regex")
    });
    if pypi_re.is_match(&norm) {
        static VENV_RE: OnceLock<Regex> = OnceLock::new();
        let venv_re = VENV_RE.get_or_init(|| {
            Regex::new(r"^(.*?)/(?:lib/[^/]+|Lib)/(?:site|dist)-packages/").expect("valid regex")
        });
        let venv = venv_re
            .captures(&norm)
            .and_then(|caps| caps.get(1))
            .map(|root| Path::new(&real_str[..root.end()]));
        let tool = match venv {
            Some(root) if root.join("uv-receipt.toml").is_file() => Some(&UV_UPGRADE),
            _ if norm.contains("/pipx/venvs/pdd-cli/") => Some(&PIPX_UPGRADE),
            _ => None,
        };
        let prefix = venv.zip(tool).and_then(|(root, tool)| {
            // Both managers address the environment by its package name within the store.
            if root.file_name()? != "pdd-cli"
                || (tool.program == "pipx" && !root.ends_with("pipx/venvs/pdd-cli"))
            {
                return None;
            }
            let store = tool.store(root)?;
            let owned = |path: &Path| {
                fs::metadata(path).is_ok_and(|meta| {
                    meta.is_dir()
                        && uid
                            .is_none_or(|u| owner_uid(path, &meta) == u && (!cfg!(unix) || u != 0))
                })
            };
            (owned(&real) && owned(root) && owned(store)).then(|| root.to_path_buf())
        });
        return InstallClassification {
            kind: "pypi".to_string(),
            prefix,
            volta_home: None,
            npm_bin: None,
            package_name: None,
            is_legacy_unscoped: false,
            real_package_root: Some(real),
            hint: Some(
                tool.map_or("pip install -U pdd-cli", |tool| tool.hint)
                    .to_string(),
            ),
        };
    }

    let pnpm_re = PNPM_RE.get_or_init(|| {
        Regex::new(r"(?:^|/)\.pnpm(?:/|$)|/pnpm/global(?:/|$)").expect("valid regex")
    });
    if pnpm_re.is_match(&norm) {
        return InstallClassification {
            kind: "pnpm".to_string(),
            prefix: None,
            volta_home: None,
            npm_bin: None,
            package_name: None,
            is_legacy_unscoped: false,
            real_package_root: Some(real),
            hint: Some("pnpm add -g @promptdriven/pdd@latest".to_string()),
        };
    }

    let npx_re = NPX_RE.get_or_init(|| Regex::new(r"(?:^|/)_npx(?:/|$)").expect("valid regex"));
    if npx_re.is_match(&norm) {
        return InstallClassification {
            kind: "npx".to_string(),
            prefix: None,
            volta_home: None,
            npm_bin: None,
            package_name: None,
            is_legacy_unscoped: false,
            real_package_root: Some(real),
            hint: Some("npm install -g @promptdriven/pdd && pdd setup".to_string()),
        };
    }

    if detect_native_pdd_binary(&real).is_some() {
        return InstallClassification {
            kind: "native-binary".to_string(),
            prefix: Some(real.clone()),
            volta_home: None,
            npm_bin: None,
            package_name: None,
            is_legacy_unscoped: false,
            real_package_root: Some(real),
            hint: None,
        };
    }

    let volta_re = VOLTA_RE.get_or_init(|| {
        Regex::new(r"^(.*?)/tools/image/packages/(@promptdriven/pdd|pdd)(?:/.*)?$")
            .expect("valid regex")
    });
    if let Some(caps) = volta_re.captures(&norm) {
        if let (Some(base_m), Some(pkg_m)) = (caps.get(1), caps.get(2)) {
            if !base_m.as_str().is_empty() {
                let derived = PathBuf::from(&real_str[..base_m.as_str().len()]);
                let env_vh = env
                    .get("VOLTA_HOME")
                    .map(|v| v.trim().trim_end_matches(['/', '\\']).to_string())
                    .filter(|v| !v.is_empty());
                let volta_home = match env_vh {
                    Some(ref ev)
                        if norm_path(&canonical_dir(Path::new(ev)).to_string_lossy())
                            == norm_path(&canonical_dir(&derived).to_string_lossy()) =>
                    {
                        PathBuf::from(ev)
                    }
                    _ => derived,
                };
                let Ok(home_info) = fs::metadata(&volta_home) else {
                    return InstallClassification::invalid(Some(real));
                };
                if let Some(u) = uid {
                    if owner_uid(&real, &info) != u || owner_uid(&volta_home, &home_info) != u {
                        return InstallClassification {
                            kind: "unowned-prefix".to_string(),
                            prefix: Some(volta_home),
                            volta_home: None,
                            npm_bin: None,
                            package_name: None,
                            is_legacy_unscoped: false,
                            real_package_root: Some(real),
                            hint: Some("npm install -g @promptdriven/pdd && pdd setup".to_string()),
                        };
                    }
                }
                let pkg_name = pkg_m.as_str().to_string();
                let npm_bin = resolve_volta_npm_bin(&volta_home);
                return InstallClassification {
                    kind: "volta".to_string(),
                    prefix: Some(volta_home.clone()),
                    volta_home: Some(volta_home),
                    npm_bin: Some(npm_bin),
                    is_legacy_unscoped: pkg_name == "pdd",
                    package_name: Some(pkg_name),
                    real_package_root: Some(real),
                    hint: None,
                };
            }
        }
    }

    let nm_re = NM_RE.get_or_init(|| {
        Regex::new(r"^(.*?)/(?:lib/)?node_modules/(@promptdriven/pdd|pdd)$").expect("valid regex")
    });
    let Some(caps) = nm_re.captures(&norm) else {
        return InstallClassification {
            kind: "unknown".to_string(),
            prefix: None,
            volta_home: None,
            npm_bin: None,
            package_name: None,
            is_legacy_unscoped: false,
            real_package_root: Some(real),
            hint: Some("npm install -g @promptdriven/pdd && pdd setup".to_string()),
        };
    };
    let prefix_len = caps.get(1).map(|m| m.as_str().len()).unwrap_or(0);
    if prefix_len == 0 {
        return InstallClassification {
            kind: "unknown".to_string(),
            prefix: None,
            volta_home: None,
            npm_bin: None,
            package_name: None,
            is_legacy_unscoped: false,
            real_package_root: Some(real),
            hint: Some("npm install -g @promptdriven/pdd && pdd setup".to_string()),
        };
    }
    let prefix = PathBuf::from(&real_str[..prefix_len]);
    if prefix.join("package.json").exists() {
        return InstallClassification {
            kind: "local-project".to_string(),
            prefix: Some(prefix),
            volta_home: None,
            npm_bin: None,
            package_name: None,
            is_legacy_unscoped: false,
            real_package_root: Some(real),
            hint: Some("npm install @promptdriven/pdd@latest".to_string()),
        };
    }
    let Ok(prefix_info) = fs::metadata(&prefix) else {
        return InstallClassification::invalid(Some(real));
    };
    if let Some(u) = uid {
        let pkg_uid = owner_uid(&real, &info);
        let prefix_uid = owner_uid(&prefix, &prefix_info);
        if pkg_uid != u || prefix_uid != u {
            let pkg_name = caps
                .get(2)
                .map(|m| m.as_str())
                .unwrap_or("@promptdriven/pdd");
            let is_legacy_unscoped = pkg_name == "pdd";
            let hint = unowned_npm_global_hint(u, pkg_uid, prefix_uid, &prefix, is_legacy_unscoped);
            return InstallClassification {
                kind: "unowned-prefix".to_string(),
                prefix: Some(prefix),
                volta_home: None,
                npm_bin: None,
                package_name: Some(pkg_name.to_string()),
                is_legacy_unscoped,
                real_package_root: Some(real),
                hint: Some(hint),
            };
        }
    }
    InstallClassification {
        kind: "npm-global".to_string(),
        prefix: Some(prefix),
        volta_home: None,
        npm_bin: None,
        package_name: None,
        is_legacy_unscoped: false,
        real_package_root: Some(real),
        hint: None,
    }
}

pub fn detect_global_install_prefix(
    package_root: &Path,
    env: &BTreeMap<String, String>,
    uid_override: Option<Option<u32>>,
) -> Option<InstallClassification> {
    let c = classify_install_kind(package_root, env, uid_override);
    if c.kind == "npm-global" || c.kind == "volta" {
        Some(c)
    } else {
        None
    }
}

pub fn is_legacy_unscoped_pdd_dir(pkg_dir: &Path, uid_override: Option<Option<u32>>) -> bool {
    let uid = uid_override.unwrap_or_else(|| Some(current_uid()));
    let Ok(info) = fs::symlink_metadata(pkg_dir) else {
        return false;
    };
    if info.file_type().is_symlink() || !info.file_type().is_dir() {
        return false;
    }
    if let Some(u) = uid {
        if metadata_uid(&info) != u {
            return false;
        }
    }
    if pkg_dir.join(".git").exists() {
        return false;
    }
    let Some(pkg) = read_json_object_quiet(&pkg_dir.join("package.json")) else {
        return false;
    };
    if pkg.get("name").and_then(|v| v.as_str()) != Some("pdd") {
        return false;
    }
    let bin_rel = match pkg.get("bin") {
        Some(serde_json::Value::String(s)) => Some(s.as_str()),
        Some(serde_json::Value::Object(m)) => m.get("pdd").and_then(|v| v.as_str()),
        _ => None,
    };
    let Some(rel) = bin_rel else {
        return false;
    };
    if rel.trim_start_matches("./") != "bin/pdd.mjs" {
        return false;
    }
    match fs::symlink_metadata(pkg_dir.join("bin/pdd.mjs")) {
        Ok(bi) => !bi.file_type().is_symlink() && bi.file_type().is_file(),
        Err(_) => false,
    }
}

const CLASSIC_LEGACY_RELS: &[&str] = &["lib/node_modules/pdd", "node_modules/pdd"];
const VOLTA_LEGACY_RELS: &[&str] = &[
    "tools/image/packages/pdd/lib/node_modules/pdd",
    "tools/image/packages/pdd/node_modules/pdd",
    "tools/image/packages/pdd",
];

pub fn has_legacy_unscoped_pdd(
    install: &InstallClassification,
    uid_override: Option<Option<u32>>,
) -> bool {
    if install.kind == "volta" {
        let Some(base) = install.volta_home.as_deref().or(install.prefix.as_deref()) else {
            return false;
        };
        return VOLTA_LEGACY_RELS
            .iter()
            .any(|rel| is_legacy_unscoped_pdd_dir(&base.join(rel), uid_override));
    }
    let Some(prefix) = install.prefix.as_deref() else {
        return false;
    };
    CLASSIC_LEGACY_RELS
        .iter()
        .any(|rel| is_legacy_unscoped_pdd_dir(&prefix.join(rel), uid_override))
}

const CLASSIC_ROOT_RELS: &[&str] = &[
    "lib/node_modules/@promptdriven/pdd",
    "node_modules/@promptdriven/pdd",
    "lib/node_modules/pdd",
    "node_modules/pdd",
];
const VOLTA_ROOT_RELS: &[&str] = &[
    "tools/image/packages/@promptdriven/pdd/lib/node_modules/@promptdriven/pdd",
    "tools/image/packages/@promptdriven/pdd/node_modules/@promptdriven/pdd",
    "tools/image/packages/@promptdriven/pdd",
    "tools/image/packages/pdd/lib/node_modules/pdd",
    "tools/image/packages/pdd/node_modules/pdd",
    "tools/image/packages/pdd",
];

pub fn resolve_installed_root(
    kind: Option<&str>,
    base: Option<&Path>,
    fallback_root: Option<&Path>,
) -> Option<PathBuf> {
    let base = base?;
    if base.as_os_str().is_empty() {
        return fallback_root.map(Path::to_path_buf);
    }
    let rels: Vec<&str> = match kind {
        Some("volta") => VOLTA_ROOT_RELS.to_vec(),
        Some(_) => CLASSIC_ROOT_RELS.to_vec(),
        None => CLASSIC_ROOT_RELS
            .iter()
            .chain(VOLTA_ROOT_RELS.iter())
            .copied()
            .collect(),
    };
    for rel in rels {
        let candidate = base.join(rel);
        if candidate.join("package.json").is_file() {
            return Some(candidate);
        }
    }
    fallback_root.map(Path::to_path_buf)
}

pub fn resolve_installed_bin_entry(pkg_root: &Path) -> Option<PathBuf> {
    if pkg_root.as_os_str().is_empty() {
        return None;
    }
    let pkg = read_json_object_quiet(&pkg_root.join("package.json"));
    let raw_bin = pkg.as_ref().and_then(|p| match p.get("bin") {
        Some(serde_json::Value::String(s)) => Some(s.as_str()),
        Some(serde_json::Value::Object(m)) => m.get("pdd").and_then(|v| v.as_str()),
        _ => None,
    });
    let rel = raw_bin
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|s| s.trim_start_matches("./"))
        .unwrap_or("bin/pdd.mjs");
    if Path::new(rel).is_absolute() {
        return None;
    }
    let real_root = canonical_dir(pkg_root);
    let candidate = pkg_root.join(rel);
    let normalized_root = pkg_root.to_path_buf();
    let lex_rel = candidate.strip_prefix(&normalized_root).ok()?;
    if lex_rel.as_os_str().is_empty()
        || lex_rel
            .components()
            .any(|c| matches!(c, std::path::Component::ParentDir))
    {
        return None;
    }
    let meta = fs::symlink_metadata(&candidate).ok()?;
    if meta.file_type().is_symlink() {
        let real_cand = canonical_dir(&candidate);
        if real_cand.strip_prefix(&real_root).is_err() || real_cand == real_root {
            return None;
        }
    }
    if fs::metadata(&candidate).ok()?.is_file() {
        let real_cand = canonical_dir(&candidate);
        if real_cand.strip_prefix(&real_root).is_err() || real_cand == real_root {
            return None;
        }
        return Some(candidate);
    }
    None
}

pub struct NpmCommandSpec {
    pub command: String,
    pub args: Vec<String>,
    pub env: BTreeMap<String, String>,
}

pub fn npm_command_for_install(
    install: &InstallClassification,
    action: &str,
    spec: &str,
    env: &BTreeMap<String, String>,
) -> NpmCommandSpec {
    let mut args = vec![action.to_string(), "-g".to_string()];
    let (command, env) = if install.kind == "volta" {
        let command = install
            .npm_bin
            .as_ref()
            .map(|p| p.to_string_lossy().into_owned())
            .or_else(|| {
                install
                    .volta_home
                    .as_deref()
                    .map(|vh| resolve_volta_npm_bin(vh).to_string_lossy().into_owned())
            })
            .unwrap_or_else(|| resolve_npm_command_for_platform(env, cfg!(windows)));
        (command, scrub_volta_env(env, install.volta_home.as_deref()))
    } else {
        let prefix = install.prefix.as_deref().unwrap_or_else(|| Path::new(""));
        args.extend([
            "--prefix".to_string(),
            prefix.to_string_lossy().into_owned(),
        ]);
        (
            resolve_npm_command_for_platform(env, cfg!(windows)),
            env.clone(),
        )
    };
    if action == "view" {
        args.extend([spec, "version", "--json", "--prefer-online"].map(str::to_string));
    } else {
        args.push("--ignore-scripts".to_string());
        args.extend(["--no-audit", "--no-fund", spec].map(str::to_string));
    }
    NpmCommandSpec { command, args, env }
}

fn is_safe_unquoted_spec(spec: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE
        .get_or_init(|| Regex::new(r"^[A-Za-z0-9@._:/+][A-Za-z0-9@._:/+#=-]*$").expect("valid re"));
    re.is_match(spec)
}

pub fn format_npm_install_command(install: &InstallClassification, spec: &str) -> String {
    let flags = "--ignore-scripts";
    let formatted_spec = if is_safe_unquoted_spec(spec) {
        spec.to_string()
    } else {
        quote_shell_arg(spec)
    };
    if install.kind == "volta" {
        return format!("npm install -g {flags} {formatted_spec}");
    }
    let prefix = install
        .prefix
        .as_ref()
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_default();
    format!(
        "npm install -g --prefix {} {flags} {formatted_spec}",
        quote_shell_arg(&prefix)
    )
}

pub fn format_npm_uninstall_command(install: &InstallClassification) -> String {
    if install.kind == "volta" {
        return "npm uninstall -g pdd".to_string();
    }
    let prefix = install
        .prefix
        .as_ref()
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_default();
    format!("npm uninstall -g --prefix {} pdd", quote_shell_arg(&prefix))
}

fn unowned_npm_global_hint(
    invoking_uid: u32,
    pkg_uid: u32,
    prefix_uid: u32,
    prefix: &Path,
    is_legacy_unscoped: bool,
) -> String {
    if cfg!(unix) && invoking_uid != 0 && (pkg_uid == 0 || prefix_uid == 0) {
        let quoted_prefix = quote_shell_arg(&prefix.to_string_lossy());
        if is_legacy_unscoped {
            format!(
                "sudo npm uninstall -g --prefix {quoted_prefix} pdd && sudo npm install -g --prefix {quoted_prefix} @promptdriven/pdd && pdd setup"
            )
        } else {
            format!("sudo npm install -g --prefix {quoted_prefix} @promptdriven/pdd && pdd setup")
        }
    } else {
        "npm install -g @promptdriven/pdd && pdd setup".to_string()
    }
}

fn metadata_uid(meta: &std::fs::Metadata) -> u32 {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        meta.uid()
    }
    #[cfg(not(unix))]
    {
        let _ = meta;
        0
    }
}

#[cfg(test)]
mod tests {
    use super::{
        resolve_npm_command_for_platform, resolve_volta_npm_bin_for_platform,
        unowned_npm_global_hint,
    };
    use std::collections::BTreeMap;
    use std::fs;
    use std::path::Path;

    #[test]
    fn windows_npm_resolution_prefers_cmd_and_volta_exe_shims() {
        let tmp = tempfile::tempdir().unwrap();
        let volta = tmp.path().join("volta");
        fs::create_dir_all(volta.join("bin")).unwrap();
        assert_eq!(
            resolve_volta_npm_bin_for_platform(&volta, false),
            volta.join("bin").join("npm")
        );
        assert_eq!(
            resolve_volta_npm_bin_for_platform(&volta, true),
            volta.join("bin").join("npm.exe")
        );
        let volta_cmd = volta.join("bin").join("npm.cmd");
        fs::write(&volta_cmd, "@echo off\r\n").unwrap();
        assert_eq!(resolve_volta_npm_bin_for_platform(&volta, true), volta_cmd);
        let volta_exe = volta.join("bin").join("npm.exe");
        fs::write(&volta_exe, b"MZ\0\0").unwrap();
        assert_eq!(resolve_volta_npm_bin_for_platform(&volta, true), volta_exe);

        let empty_env = BTreeMap::new();
        assert_eq!(resolve_npm_command_for_platform(&empty_env, false), "npm");
        assert_eq!(
            resolve_npm_command_for_platform(&empty_env, true),
            "npm.cmd"
        );

        let node_dir = tmp.path().join("nodejs");
        fs::create_dir_all(&node_dir).unwrap();
        let npm_cmd = node_dir.join("npm.cmd");
        fs::write(&npm_cmd, "@echo off\r\n").unwrap();
        let mut env_cmd = BTreeMap::new();
        env_cmd.insert("Path".to_string(), node_dir.to_string_lossy().into_owned());
        assert_eq!(
            resolve_npm_command_for_platform(&env_cmd, true),
            npm_cmd.to_string_lossy()
        );

        let mut env_volta = BTreeMap::new();
        env_volta.insert(
            "Path".to_string(),
            volta.join("bin").to_string_lossy().into_owned(),
        );
        fs::remove_file(&volta_cmd).unwrap();
        assert_eq!(
            resolve_npm_command_for_platform(&env_volta, true),
            volta_exe.to_string_lossy()
        );
    }

    #[test]
    fn unowned_npm_global_hint_uses_sudo_and_quoted_prefix_only_for_root_owned_unix() {
        let usr_local = Path::new("/usr/local");
        let spaced = Path::new("/opt/root's npm");
        let root_scoped = if cfg!(unix) {
            "sudo npm install -g --prefix '/usr/local' @promptdriven/pdd && pdd setup"
        } else {
            "npm install -g @promptdriven/pdd && pdd setup"
        };
        let root_legacy = if cfg!(unix) {
            "sudo npm uninstall -g --prefix '/usr/local' pdd && sudo npm install -g --prefix '/usr/local' @promptdriven/pdd && pdd setup"
        } else {
            "npm install -g @promptdriven/pdd && pdd setup"
        };
        let root_spaced = if cfg!(unix) {
            "sudo npm install -g --prefix '/opt/root'\\''s npm' @promptdriven/pdd && pdd setup"
        } else {
            "npm install -g @promptdriven/pdd && pdd setup"
        };
        assert_eq!(
            unowned_npm_global_hint(1000, 0, 0, usr_local, false),
            root_scoped
        );
        assert_eq!(
            unowned_npm_global_hint(1000, 1000, 0, usr_local, false),
            root_scoped
        );
        assert_eq!(
            unowned_npm_global_hint(1000, 0, 1000, usr_local, false),
            root_scoped
        );
        assert_eq!(
            unowned_npm_global_hint(1000, 0, 0, usr_local, true),
            root_legacy
        );
        assert_eq!(
            unowned_npm_global_hint(1000, 0, 0, spaced, false),
            root_spaced
        );
        assert_eq!(
            unowned_npm_global_hint(1000, 1001, 1001, usr_local, false),
            "npm install -g @promptdriven/pdd && pdd setup"
        );
        assert_eq!(
            unowned_npm_global_hint(0, 1000, 1000, usr_local, false),
            "npm install -g @promptdriven/pdd && pdd setup"
        );
    }
}
