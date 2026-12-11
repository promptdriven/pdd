// Prompt: prompts/cli/path-diagnostic.prompt.md

use super::super::kind::{
    classify_install_kind, is_native_binary, norm_path, quote_shell_arg, resolve_installed_root,
};
use super::python_meta::{extract_python_shebang_prefix, inspect_python_pdd_install};
use pdd_infra::fs_safe::read_json_object_quiet;
use pdd_infra::redact::strip_ansi;
use pdd_infra::subprocess::{lookup_env_ci, lookup_path_env};
use regex::Regex;
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const MAX_WRAPPER_BYTES: u64 = 8192;

const DEFAULT_TIMEOUT_MS: u64 = 1500;
const MIN_TIMEOUT_MS: u64 = 100;
const MAX_TIMEOUT_MS: u64 = 5000;

pub(crate) fn clean_diag_text(text: &str) -> String {
    let stripped = strip_ansi(text);
    let cleaned: String = stripped
        .chars()
        .map(|c| {
            let code = c as u32;
            if code < 0x20 || code == 0x7f {
                ' '
            } else {
                c
            }
        })
        .collect();
    cleaned
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .chars()
        .take(240)
        .collect()
}

pub(crate) fn safe_quote_shell_path(target_path: &str) -> String {
    if !target_path.chars().any(|c| {
        let code = c as u32;
        code < 0x20 || code == 0x7f
    }) {
        return quote_shell_arg(target_path);
    }
    let mut out = String::from("$'");
    for ch in target_path.chars() {
        let code = ch as u32;
        match ch {
            '\\' => out.push_str("\\\\"),
            '\'' => out.push_str("\\'"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            _ if code < 0x20 || code == 0x7f => out.push_str(&format!("\\x{code:02x}")),
            _ => out.push(ch),
        }
    }
    out.push('\'');
    out
}

pub(crate) fn resolve_safe_home(
    explicit_home: Option<&Path>,
    env: &BTreeMap<String, String>,
) -> String {
    let valid_abs = |val: &str| -> Option<String> {
        let t = val.trim();
        (!t.is_empty() && Path::new(t).is_absolute()).then(|| t.to_string())
    };
    if let Some(h) = explicit_home.and_then(|p| valid_abs(&p.to_string_lossy())) {
        return h;
    }
    if let Some(h) = lookup_env_ci(env, "HOME")
        .or_else(|| lookup_env_ci(env, "USERPROFILE"))
        .and_then(valid_abs)
    {
        return h;
    }
    dirs::home_dir()
        .and_then(|p| valid_abs(&p.to_string_lossy()))
        .unwrap_or_default()
}

pub fn shorten_home_path(target_path: &str, home: Option<&str>) -> String {
    if target_path.is_empty() {
        return String::new();
    }
    let Some(home) = home.filter(|h| !h.is_empty()) else {
        return target_path.to_string();
    };
    let trimmed_home = if home.len() > 1 {
        home.trim_end_matches(['/', '\\'])
    } else {
        home
    };
    if trimmed_home.is_empty() || trimmed_home == "/" {
        return target_path.to_string();
    }
    if target_path == trimmed_home {
        return "~".to_string();
    }
    if target_path.starts_with(&format!("{trimmed_home}/"))
        || target_path.starts_with(&format!("{trimmed_home}\\"))
    {
        return format!("~{}", &target_path[trimmed_home.len()..]);
    }
    target_path.to_string()
}

pub(super) fn safe_realpath(target: &Path) -> Option<PathBuf> {
    fs::canonicalize(target).ok()
}

pub(crate) fn is_executable_file(target: &Path) -> bool {
    match fs::metadata(target) {
        Ok(m) => is_executable_metadata(&m),
        Err(_) => false,
    }
}

fn read_small_text(target: &Path, max_bytes: u64) -> Option<String> {
    let st = fs::metadata(target).ok()?;
    if !st.is_file() || st.len() > max_bytes {
        return None;
    }
    fs::read_to_string(target).ok()
}

pub(super) fn clamp_timeout(value: Option<u64>) -> u64 {
    value
        .unwrap_or(DEFAULT_TIMEOUT_MS)
        .clamp(MIN_TIMEOUT_MS, MAX_TIMEOUT_MS)
}

fn normalize_lexical(path: &Path) -> PathBuf {
    use std::path::Component;
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    out.push(comp.as_os_str());
                }
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

pub(super) fn pdd_bin_names_for_platform(is_windows: bool) -> &'static [&'static str] {
    if is_windows {
        &["pdd.cmd", "pdd.exe", "pdd"]
    } else {
        &["pdd"]
    }
}

pub(super) fn pdd_bin_names() -> &'static [&'static str] {
    pdd_bin_names_for_platform(cfg!(windows))
}

pub(super) fn path_list(env: &BTreeMap<String, String>, cwd: &Path) -> Vec<PathBuf> {
    let Some(raw) = lookup_path_env(env).filter(|s| !s.is_empty()) else {
        return Vec::new();
    };
    std::env::split_paths(raw)
        .map(|entry| {
            if entry.as_os_str().is_empty() {
                normalize_lexical(cwd)
            } else if entry.is_absolute() {
                normalize_lexical(&entry)
            } else {
                normalize_lexical(&cwd.join(&entry))
            }
        })
        .collect()
}

fn compare_semver_desc(a: &str, b: &str) -> std::cmp::Ordering {
    let parts = |s: &str| -> [u64; 3] {
        let stripped = s.trim_start_matches(['v', 'V']);
        let mut out = [0u64; 3];
        for (i, seg) in stripped.split('.').take(3).enumerate() {
            let digits: String = seg.chars().take_while(|c| c.is_ascii_digit()).collect();
            out[i] = digits.parse().unwrap_or(0);
        }
        out
    };
    parts(b).cmp(&parts(a)).then_with(|| b.cmp(a))
}

fn bounded_subdirs(parent: &Path, limit: usize) -> Vec<String> {
    let Ok(rd) = fs::read_dir(parent) else {
        return Vec::new();
    };
    let mut names: Vec<String> = rd
        .flatten()
        .filter_map(|e| {
            let s = e.file_name().to_string_lossy().into_owned();
            (!s.is_empty() && !s.starts_with('.')).then_some(s)
        })
        .collect();
    names.sort_by(|a, b| compare_semver_desc(a, b));
    names.truncate(limit);
    names
}

fn find_enclosing_pdd_package(
    real_bin_path: &Path,
) -> Option<(PathBuf, serde_json::Map<String, serde_json::Value>)> {
    let mut dirs = Vec::new();
    if let Some(p1) = real_bin_path.parent() {
        dirs.push(p1.to_path_buf());
        if let Some(p2) = p1.parent() {
            dirs.push(p2.to_path_buf());
        }
    }
    let norm_bin = norm_path(
        &safe_realpath(real_bin_path)
            .unwrap_or_else(|| real_bin_path.to_path_buf())
            .to_string_lossy(),
    );
    for dir in dirs {
        if dir.parent() == Some(dir.as_path()) {
            continue;
        }
        let Some(pkg) = read_json_object_quiet(&dir.join("package.json")) else {
            continue;
        };
        let name = pkg.get("name").and_then(|v| v.as_str()).unwrap_or("");
        let bin_rel = match pkg.get("bin") {
            Some(serde_json::Value::String(s)) => Some(s.as_str()),
            Some(serde_json::Value::Object(m)) => m.get("pdd").and_then(|v| v.as_str()),
            _ => None,
        };
        let matches_bin = bin_rel.is_some_and(|rel| {
            let cand = dir.join(rel);
            let norm_c = norm_path(&safe_realpath(&cand).unwrap_or(cand).to_string_lossy());
            norm_c == norm_bin
        });
        if name == "@promptdriven/pdd" || name == "pdd" || matches_bin {
            let root = safe_realpath(&dir).unwrap_or(dir);
            return Some((root, pkg));
        }
    }
    None
}

#[derive(Debug, Clone)]
pub struct ResolvedPddTarget {
    pub real_path: PathBuf,
    pub package_root: Option<PathBuf>,
    pub volta_home: Option<PathBuf>,
    pub package_name: Option<String>,
    pub wrapper_kind: Option<String>,
}

fn resolve_volta_package_in_home(
    volta_home: &Path,
    is_shim_binary: bool,
) -> Option<ResolvedPddTarget> {
    let bin_meta = read_json_object_quiet(&volta_home.join("tools/user/bins/pdd.json"));
    let mut pkg_names = Vec::new();
    if let Some(p) = bin_meta
        .as_ref()
        .and_then(|m| m.get("package"))
        .and_then(|v| v.as_str())
        .filter(|s| !s.is_empty())
    {
        pkg_names.push(p.to_string());
    }
    if is_shim_binary && pkg_names.is_empty() {
        pkg_names.push("@promptdriven/pdd".to_string());
        pkg_names.push("pdd".to_string());
    }

    for pkg_name in &pkg_names {
        let rels = [
            format!("tools/image/packages/{pkg_name}/lib/node_modules/{pkg_name}"),
            format!("tools/image/packages/{pkg_name}/node_modules/{pkg_name}"),
            format!("tools/image/packages/{pkg_name}"),
        ];
        for rel in &rels {
            let root = volta_home.join(rel);
            let target_bin = root.join("bin/pdd.mjs");
            if is_executable_file(&target_bin)
                || read_json_object_quiet(&root.join("package.json")).is_some()
            {
                let canon_bin = safe_realpath(&target_bin).unwrap_or(target_bin);
                let canon_root = safe_realpath(&root).unwrap_or(root);
                return Some(ResolvedPddTarget {
                    real_path: canon_bin,
                    package_root: Some(canon_root),
                    volta_home: Some(volta_home.to_path_buf()),
                    package_name: Some(pkg_name.clone()),
                    wrapper_kind: Some("volta".to_string()),
                });
            }
        }
    }

    if is_shim_binary {
        if let Some(root) = resolve_installed_root(Some("volta"), Some(volta_home), None) {
            let target_bin = root.join("bin/pdd.mjs");
            let pkg_name = read_json_object_quiet(&root.join("package.json"))
                .and_then(|p| p.get("name").and_then(|v| v.as_str()).map(str::to_string));
            return Some(ResolvedPddTarget {
                real_path: safe_realpath(&target_bin).unwrap_or(target_bin),
                package_root: Some(safe_realpath(&root).unwrap_or(root)),
                volta_home: Some(volta_home.to_path_buf()),
                package_name: pkg_name,
                wrapper_kind: Some("volta".to_string()),
            });
        }
    }
    None
}

fn resolve_volta_bin_target(
    bin_path: &Path,
    real_path: &Path,
    env: &BTreeMap<String, String>,
    home: &str,
) -> Option<ResolvedPddTarget> {
    static SHIM_RE: OnceLock<Regex> = OnceLock::new();
    static DOT_VOLTA_RE: OnceLock<Regex> = OnceLock::new();
    let shim_re = SHIM_RE.get_or_init(|| {
        Regex::new(r"(?i)(?:/volta-shim(?:\.exe)?|/bin/volta(?:\.exe)?)$").expect("valid regex")
    });
    let dot_volta_re =
        DOT_VOLTA_RE.get_or_init(|| Regex::new(r"(?i)(?:^|/)\.volta$").expect("valid regex"));

    let norm_real = norm_path(&real_path.to_string_lossy());
    let is_shim_binary = shim_re.is_match(&norm_real);
    let bin_dir = bin_path.parent()?;
    let parent_of_bin = bin_dir.parent();
    let env_volta = env
        .get("VOLTA_HOME")
        .map(|s| s.trim().trim_end_matches(['/', '\\']).to_string())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from);
    let default_volta = (!home.is_empty()).then(|| Path::new(home).join(".volta"));

    let mut candidates = Vec::new();
    let mut seen = HashSet::new();
    let mut push_home = |cand: Option<PathBuf>| {
        if let Some(c) = cand {
            let key = norm_path(
                &safe_realpath(&c)
                    .unwrap_or_else(|| c.clone())
                    .to_string_lossy(),
            );
            if seen.insert(key) {
                candidates.push(c);
            }
        }
    };

    let parent_is_bin = bin_dir
        .file_name()
        .map(|n| n.to_string_lossy().eq_ignore_ascii_case("bin"))
        .unwrap_or(false);
    if parent_is_bin {
        if let Some(pob) = parent_of_bin {
            let canon_parent = norm_path(
                &safe_realpath(pob)
                    .unwrap_or_else(|| pob.to_path_buf())
                    .to_string_lossy(),
            );
            let matches_known = [env_volta.as_ref(), default_volta.as_ref()]
                .into_iter()
                .flatten()
                .any(|v| {
                    norm_path(
                        &safe_realpath(v)
                            .unwrap_or_else(|| v.clone())
                            .to_string_lossy(),
                    ) == canon_parent
                });
            if matches_known
                || dot_volta_re.is_match(&norm_path(&pob.to_string_lossy()))
                || is_shim_binary
            {
                push_home(Some(pob.to_path_buf()));
            }
        }
    }
    if is_shim_binary {
        push_home(env_volta);
        push_home(default_volta);
        if real_path
            .parent()
            .and_then(|d| d.file_name())
            .map(|n| n.to_string_lossy().eq_ignore_ascii_case("bin"))
            .unwrap_or(false)
        {
            if let Some(gp) = real_path.parent().and_then(|d| d.parent()) {
                push_home(Some(gp.to_path_buf()));
            }
        }
    }

    if candidates.is_empty() {
        return None;
    }
    for vh in &candidates {
        if let Some(res) = resolve_volta_package_in_home(vh, is_shim_binary) {
            return Some(res);
        }
    }
    Some(ResolvedPddTarget {
        real_path: real_path.to_path_buf(),
        package_root: None,
        volta_home: candidates.into_iter().next(),
        package_name: None,
        wrapper_kind: Some("volta".to_string()),
    })
}

fn resolve_pnpm_wrapper_target(bin_path: &Path, real_path: &Path) -> Option<ResolvedPddTarget> {
    static PNPM_BIN_RE: OnceLock<Regex> = OnceLock::new();
    static PNPM_REAL_RE: OnceLock<Regex> = OnceLock::new();
    static PATTERNS: OnceLock<Vec<(Regex, bool)>> = OnceLock::new();

    let pnpm_bin_re = PNPM_BIN_RE.get_or_init(|| {
        Regex::new(r"(?i)(?:^|/)(?:library/pnpm|\.local/share/pnpm|pnpm)(?:/|$)")
            .expect("valid regex")
    });
    let pnpm_real_re = PNPM_REAL_RE.get_or_init(|| {
        Regex::new(r"(?i)(?:^|/)(?:\.pnpm|pnpm/global)(?:/|$)").expect("valid regex")
    });
    let norm_bin = norm_path(&bin_path.to_string_lossy());
    let norm_real = norm_path(&real_path.to_string_lossy());
    let looks_pnpm = pnpm_bin_re.is_match(&norm_bin) || pnpm_real_re.is_match(&norm_real);

    let Some(text) = read_small_text(real_path, MAX_WRAPPER_BYTES) else {
        return looks_pnpm.then(|| ResolvedPddTarget {
            real_path: real_path.to_path_buf(),
            package_root: None,
            volta_home: None,
            package_name: None,
            wrapper_kind: Some("pnpm".to_string()),
        });
    };

    let mut base_dirs = Vec::new();
    if let Some(d) = real_path.parent() {
        base_dirs.push(d.to_path_buf());
    }
    if let Some(d) = bin_path.parent() {
        if !base_dirs.iter().any(|x| x == d) {
            base_dirs.push(d.to_path_buf());
        }
    }

    let patterns = PATTERNS.get_or_init(|| {
        vec![
            (
                Regex::new(
                    r#"(?i)["']\$\{?basedir\}?[\\/]([^"'\r\n`]+?[\\/]bin[\\/]pdd\.mjs)["']"#,
                )
                .expect("valid regex"),
                true,
            ),
            (
                Regex::new(r#"(?i)\$\{?basedir\}?[\\/]([^"'\s`]+?[\\/]bin[\\/]pdd\.mjs)"#)
                    .expect("valid regex"),
                true,
            ),
            (
                Regex::new(r#"(?i)%(?:~dp0|dp0%)[\\/]([^"'\r\n]+?[\\/]bin[\\/]pdd\.mjs)"#)
                    .expect("valid regex"),
                true,
            ),
            (
                Regex::new(r#"(?i)["']((?:/|[A-Za-z]:[\\/])[^"'\r\n]+?[\\/]bin[\\/]pdd\.mjs)["']"#)
                    .expect("valid regex"),
                false,
            ),
        ]
    });

    for (re, rel) in patterns {
        let Some(caps) = re.captures(&text) else {
            continue;
        };
        let Some(m) = caps.get(1) else {
            continue;
        };
        let to_try: Vec<PathBuf> = if *rel {
            let sub = m.as_str().replace('\\', "/");
            base_dirs.iter().map(|b| b.join(&sub)).collect()
        } else {
            vec![PathBuf::from(m.as_str())]
        };
        for cand in to_try {
            if cand.is_file() {
                let canon = safe_realpath(&cand).unwrap_or(cand);
                let is_pnpm =
                    looks_pnpm || pnpm_real_re.is_match(&norm_path(&canon.to_string_lossy()));
                return Some(ResolvedPddTarget {
                    real_path: canon,
                    package_root: None,
                    volta_home: None,
                    package_name: None,
                    wrapper_kind: is_pnpm.then(|| "pnpm".to_string()),
                });
            }
        }
    }

    looks_pnpm.then(|| ResolvedPddTarget {
        real_path: real_path.to_path_buf(),
        package_root: None,
        volta_home: None,
        package_name: None,
        wrapper_kind: Some("pnpm".to_string()),
    })
}

pub fn resolve_canonical_pdd_target(
    bin_path: &Path,
    env: &BTreeMap<String, String>,
    home: Option<&Path>,
) -> ResolvedPddTarget {
    let safe_home = resolve_safe_home(home, env);
    let real_path = safe_realpath(bin_path).unwrap_or_else(|| bin_path.to_path_buf());
    if let Some(volta) = resolve_volta_bin_target(bin_path, &real_path, env, &safe_home) {
        return volta;
    }
    if let Some(pnpm) = resolve_pnpm_wrapper_target(bin_path, &real_path) {
        return pnpm;
    }
    ResolvedPddTarget {
        real_path,
        package_root: None,
        volta_home: None,
        package_name: None,
        wrapper_kind: None,
    }
}

fn is_python_executable(bin_path: &Path, real_path: &Path, env: &BTreeMap<String, String>) -> bool {
    static PY_PATH_RE: OnceLock<Regex> = OnceLock::new();
    static SHEBANG_RE: OnceLock<Regex> = OnceLock::new();
    static IMPORT_RE: OnceLock<Regex> = OnceLock::new();

    let norm_bin = norm_path(&bin_path.to_string_lossy());
    let norm_real = norm_path(&real_path.to_string_lossy());
    for var in ["CONDA_PREFIX", "VIRTUAL_ENV"] {
        if let Some(prefix) = env.get(var).map(|s| s.trim()).filter(|s| !s.is_empty()) {
            let np = format!("{}/", norm_path(prefix));
            if norm_bin.starts_with(&np) || norm_real.starts_with(&np) {
                return true;
            }
        }
    }
    let py_path_re = PY_PATH_RE.get_or_init(|| {
        Regex::new(r"(?i)(?:^|/)(?:miniconda\d*|anaconda\d*|miniforge\d*|mambaforge\d*|conda|pipx/venvs|uv/tools|site-packages|dist-packages|\.venv|venv|virtualenv)(?:/|$)").expect("valid regex")
    });
    if py_path_re.is_match(&norm_bin) || py_path_re.is_match(&norm_real) {
        return true;
    }
    if let Some(head) = read_small_text(real_path, 2048) {
        let first_line = head.lines().next().unwrap_or("");
        let shebang_re = SHEBANG_RE
            .get_or_init(|| Regex::new(r"(?i)^#!.*\bpython[0-9.]*\b").expect("valid regex"));
        let import_re = IMPORT_RE
            .get_or_init(|| Regex::new(r"(?:from|import)\s+pdd(?:_cli|\b)").expect("valid regex"));
        if shebang_re.is_match(first_line) || import_re.is_match(&head) {
            return true;
        }
    }
    extract_python_shebang_prefix(real_path).is_some()
}

fn extract_manager_prefix(target_path: &Path) -> Option<String> {
    static MGR_PATTERNS: OnceLock<Vec<Regex>> = OnceLock::new();
    let raw_norm = target_path
        .to_string_lossy()
        .replace('\\', "/")
        .trim_end_matches('/')
        .to_string();
    let patterns = MGR_PATTERNS.get_or_init(|| {
        [
            r"(?i)^(.*\/\.nvm\/versions\/node\/[^/]+)\/bin\/[^/]+$",
            r"(?i)^(.*\/fnm\/node-versions\/[^/]+\/installation)\/bin\/[^/]+$",
            r"(?i)^(.*\/fnm\/aliases\/[^/]+)\/bin\/[^/]+$",
            r"(?i)^(.*\/fnm\/current)\/bin\/[^/]+$",
            r"(?i)^(.*\/mise\/installs\/node\/[^/]+)\/bin\/[^/]+$",
            r"(?i)^(.*\/\.?asdf\/installs\/nodejs\/[^/]+)\/bin\/[^/]+$",
            r"(?i)^(.*\/\.npm-global)\/bin\/[^/]+$",
            r"(?i)^(\/opt\/homebrew|\/usr\/local)\/(?:lib\/)?node_modules\/(?:@promptdriven\/pdd|pdd)(?:\/.*)?$",
        ]
        .into_iter()
        .map(|p| Regex::new(p).expect("valid regex"))
        .collect()
    });
    for re in patterns {
        if let Some(caps) = re.captures(&raw_norm) {
            if let Some(m) = caps.get(1) {
                return Some(m.as_str().to_string());
            }
        }
    }
    None
}

pub(super) struct ClassifiedBinary {
    pub(super) kind: String,
    pub(super) prefix: Option<String>,
    pub(super) volta_home: Option<String>,
    pub(super) package_name: Option<String>,
    pub(super) version: Option<String>,
}

pub(super) fn classify_binary_install(
    bin_path: &Path,
    real_path: &Path,
    resolved: &ResolvedPddTarget,
    env: &BTreeMap<String, String>,
    uid_override: Option<Option<u32>>,
) -> ClassifiedBinary {
    static CELLAR_PDD_RE: OnceLock<Regex> = OnceLock::new();
    static BREW_RE: OnceLock<Regex> = OnceLock::new();

    let pkg_info = if let Some(ref root) = resolved.package_root {
        Some((
            root.clone(),
            read_json_object_quiet(&root.join("package.json")),
        ))
    } else {
        find_enclosing_pdd_package(real_path).map(|(r, p)| (r, Some(p)))
    };

    let pkg = pkg_info.as_ref().and_then(|(_, p)| p.as_ref());
    let package_name = pkg
        .and_then(|p| p.get("name").and_then(|v| v.as_str()).map(str::to_string))
        .or_else(|| resolved.package_name.clone());
    let package_version = pkg
        .and_then(|p| p.get("version").and_then(|v| v.as_str()))
        .filter(|s| !s.is_empty())
        .map(str::to_string);

    if let Some((ref pkg_root, _)) = pkg_info {
        let c = classify_install_kind(pkg_root, env, uid_override);
        if c.kind == "git-checkout" {
            return ClassifiedBinary {
                kind: "git-checkout".to_string(),
                prefix: Some(pkg_root.to_string_lossy().into_owned()),
                volta_home: None,
                package_name,
                version: package_version,
            };
        }
        if c.kind == "volta" {
            let vh = c.volta_home.map(|p| p.to_string_lossy().into_owned());
            return ClassifiedBinary {
                kind: if package_name.as_deref() == Some("pdd") {
                    "legacy-unscoped-pdd".to_string()
                } else {
                    "volta".to_string()
                },
                prefix: vh.clone(),
                volta_home: vh,
                package_name: package_name.or(c.package_name),
                version: package_version,
            };
        }
        if c.kind == "pnpm" || resolved.wrapper_kind.as_deref() == Some("pnpm") {
            return ClassifiedBinary {
                kind: "pnpm".to_string(),
                prefix: None,
                volta_home: None,
                package_name,
                version: package_version,
            };
        }
        if c.kind == "pypi" {
            let (py_prefix, py_version) = if package_version.is_none() {
                inspect_python_pdd_install(bin_path, real_path)
            } else {
                (None, None)
            };
            return ClassifiedBinary {
                kind: "pypi".to_string(),
                prefix: py_prefix,
                volta_home: None,
                package_name,
                version: package_version.or(py_version),
            };
        }
        if package_name.as_deref() == Some("pdd") {
            return ClassifiedBinary {
                kind: "legacy-unscoped-pdd".to_string(),
                prefix: c
                    .prefix
                    .map(|p| p.to_string_lossy().into_owned())
                    .or_else(|| extract_manager_prefix(real_path))
                    .or_else(|| extract_manager_prefix(bin_path)),
                volta_home: None,
                package_name: Some("pdd".to_string()),
                version: package_version,
            };
        }
        let cellar_re = CELLAR_PDD_RE.get_or_init(|| {
            Regex::new(r"(?i)(?:^|/)(?:cellar|linuxbrew/cellar)/pdd(?:/|$)").expect("valid regex")
        });
        if cellar_re.is_match(&norm_path(&real_path.to_string_lossy())) {
            return ClassifiedBinary {
                kind: "homebrew".to_string(),
                prefix: None,
                volta_home: None,
                package_name,
                version: package_version,
            };
        }
        if c.kind == "native-binary" {
            return ClassifiedBinary {
                kind: "native-binary".to_string(),
                prefix: c.prefix.map(|p| p.to_string_lossy().into_owned()),
                volta_home: None,
                package_name,
                version: package_version,
            };
        }
        if c.kind == "npm-global" || c.kind == "unowned-prefix" {
            return ClassifiedBinary {
                kind: "npm-global".to_string(),
                prefix: c.prefix.map(|p| p.to_string_lossy().into_owned()),
                volta_home: None,
                package_name,
                version: package_version,
            };
        }
        if c.kind == "local-project" || c.kind == "npx" {
            return ClassifiedBinary {
                kind: "other".to_string(),
                prefix: c.prefix.map(|p| p.to_string_lossy().into_owned()),
                volta_home: None,
                package_name,
                version: package_version,
            };
        }
    }

    if resolved.wrapper_kind.as_deref() == Some("volta") {
        let vh = resolved
            .volta_home
            .as_ref()
            .map(|p| p.to_string_lossy().into_owned());
        return ClassifiedBinary {
            kind: "volta".to_string(),
            prefix: vh.clone(),
            volta_home: vh,
            package_name,
            version: package_version,
        };
    }
    if resolved.wrapper_kind.as_deref() == Some("pnpm") {
        return ClassifiedBinary {
            kind: "pnpm".to_string(),
            prefix: None,
            volta_home: None,
            package_name,
            version: package_version,
        };
    }
    if is_python_executable(bin_path, real_path, env) {
        let (prefix, py_version) = inspect_python_pdd_install(bin_path, real_path);
        return ClassifiedBinary {
            kind: "pypi".to_string(),
            prefix,
            volta_home: None,
            package_name: Some("pdd-cli".to_string()),
            version: package_version.or(py_version),
        };
    }
    let brew_re = BREW_RE.get_or_init(|| {
        Regex::new(r"(?i)(?:^|/)(?:opt/homebrew|usr/local/cellar|home/linuxbrew)(?:/|$)")
            .expect("valid regex")
    });
    if brew_re.is_match(&norm_path(&bin_path.to_string_lossy()))
        || brew_re.is_match(&norm_path(&real_path.to_string_lossy()))
    {
        return ClassifiedBinary {
            kind: "homebrew".to_string(),
            prefix: None,
            volta_home: None,
            package_name,
            version: package_version,
        };
    }
    if let Some(mgr) =
        extract_manager_prefix(real_path).or_else(|| extract_manager_prefix(bin_path))
    {
        return ClassifiedBinary {
            kind: "npm-global".to_string(),
            prefix: Some(mgr),
            volta_home: None,
            package_name,
            version: package_version,
        };
    }
    let fallback_kind = if is_native_binary(real_path) {
        "native-binary"
    } else {
        "other"
    };
    ClassifiedBinary {
        kind: fallback_kind.to_string(),
        prefix: None,
        volta_home: None,
        package_name,
        version: package_version,
    }
}

pub(super) fn remediation_for_install(
    path: &str,
    real_path: &str,
    info: &ClassifiedBinary,
    is_current: bool,
    home: &str,
) -> Option<String> {
    if is_current {
        return None;
    }
    let norm_bin = norm_path(path).to_ascii_lowercase();
    let norm_real = norm_path(real_path).to_ascii_lowercase();
    Some(match info.kind.as_str() {
        "volta" => {
            if info.package_name.as_deref() == Some("pdd") {
                "volta uninstall pdd".to_string()
            } else {
                "volta uninstall @promptdriven/pdd".to_string()
            }
        }
        "legacy-unscoped-pdd" => {
            if info.volta_home.is_some() {
                "volta uninstall pdd".to_string()
            } else if let Some(ref p) = info.prefix {
                format!("npm uninstall -g pdd --prefix {}", safe_quote_shell_path(p))
            } else {
                "npm uninstall -g pdd".to_string()
            }
        }
        "npm-global" => {
            if let Some(ref p) = info.prefix {
                format!(
                    "npm uninstall -g @promptdriven/pdd --prefix {}",
                    safe_quote_shell_path(p)
                )
            } else {
                "npm uninstall -g @promptdriven/pdd".to_string()
            }
        }
        "pnpm" => {
            if info.package_name.as_deref() == Some("pdd") {
                "pnpm remove -g pdd".to_string()
            } else {
                "pnpm remove -g @promptdriven/pdd".to_string()
            }
        }
        "homebrew" => "brew uninstall pdd".to_string(),
        "pypi" => {
            let norm_prefix = info
                .prefix
                .as_deref()
                .map(|p| norm_path(p).to_ascii_lowercase())
                .unwrap_or_default();
            let has_seg = |hay: &str, needle: &str| {
                hay.contains(&format!("{needle}/")) || hay.ends_with(needle)
            };
            if has_seg(&norm_bin, "/uv/tools")
                || has_seg(&norm_real, "/uv/tools")
                || has_seg(&norm_prefix, "/uv/tools")
            {
                "uv tool uninstall pdd-cli".to_string()
            } else if has_seg(&norm_bin, "/pipx/venvs")
                || has_seg(&norm_real, "/pipx/venvs")
                || has_seg(&norm_prefix, "/pipx/venvs")
            {
                "pipx uninstall pdd-cli".to_string()
            } else {
                "pip uninstall pdd-cli".to_string()
            }
        }
        "git-checkout" => {
            let dir = Path::new(path)
                .parent()
                .map(|p| p.to_string_lossy().into_owned())
                .unwrap_or_default();
            format!(
                "Remove {} from PATH (Git checkout)",
                clean_diag_text(&shorten_home_path(&dir, Some(home)))
            )
        }
        _ => format!("rm -f {}", safe_quote_shell_path(path)),
    })
}

pub(super) struct CandidatePath {
    pub(super) path: PathBuf,
    pub(super) source: String,
    pub(super) path_index: Option<usize>,
}

pub(super) fn collect_candidate_paths(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    home: &str,
    system_roots: Option<&[PathBuf]>,
    max_version_dirs: usize,
) -> Vec<CandidatePath> {
    let mut entries = Vec::new();
    let mut seen = HashSet::new();

    let mut path_rank = 0usize;
    for dir in path_list(env, cwd) {
        for name in pdd_bin_names() {
            let full = dir.join(name);
            let key = norm_path(&full.to_string_lossy());
            if !seen.contains(&key) && is_executable_file(&full) {
                path_rank += 1;
                seen.insert(key);
                entries.push(CandidatePath {
                    path: full,
                    source: "path".to_string(),
                    path_index: Some(path_rank),
                });
            }
        }
    }

    let mut add = |candidate: PathBuf, source: &str, path_index: Option<usize>| {
        if candidate.as_os_str().is_empty() {
            return;
        }
        let resolved = if candidate.is_absolute() {
            candidate
        } else {
            cwd.join(candidate)
        };
        let key = norm_path(&resolved.to_string_lossy());
        if seen.contains(&key) || !is_executable_file(&resolved) {
            return;
        }
        seen.insert(key);
        entries.push(CandidatePath {
            path: resolved,
            source: source.to_string(),
            path_index,
        });
    };

    let mut volta_roots = Vec::new();
    if let Some(v) = env
        .get("VOLTA_HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        volta_roots.push(PathBuf::from(v));
    }
    if !home.is_empty() {
        let h = Path::new(home).join(".volta");
        if !volta_roots.contains(&h) {
            volta_roots.push(h);
        }
    }
    for vh in &volta_roots {
        for name in pdd_bin_names() {
            add(vh.join("bin").join(name), "volta", None);
        }
        for pkg_name in ["@promptdriven/pdd", "pdd"] {
            for rel in [
                format!("tools/image/packages/{pkg_name}/lib/node_modules/{pkg_name}/bin/pdd.mjs"),
                format!("tools/image/packages/{pkg_name}/node_modules/{pkg_name}/bin/pdd.mjs"),
                format!("tools/image/packages/{pkg_name}/bin/pdd.mjs"),
            ] {
                add(vh.join(rel), "volta", None);
            }
        }
    }

    let mut nvm_dirs = Vec::new();
    if let Some(v) = env
        .get("NVM_DIR")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        nvm_dirs.push(PathBuf::from(v));
    }
    if !home.is_empty() {
        let h = Path::new(home).join(".nvm");
        if !nvm_dirs.contains(&h) {
            nvm_dirs.push(h);
        }
    }
    for nvm_dir in &nvm_dirs {
        let vr = nvm_dir.join("versions/node");
        for ver in bounded_subdirs(&vr, max_version_dirs) {
            add(vr.join(&ver).join("bin/pdd"), "nvm", None);
        }
    }

    let mut fnm_dirs = Vec::new();
    if let Some(v) = env
        .get("FNM_DIR")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        fnm_dirs.push(PathBuf::from(v));
    }
    if !home.is_empty() {
        for sub in [".local/share/fnm", "Library/Application Support/fnm"] {
            let p = Path::new(home).join(sub);
            if !fnm_dirs.contains(&p) {
                fnm_dirs.push(p);
            }
        }
    }
    for fd in &fnm_dirs {
        add(fd.join("current/bin/pdd"), "fnm", None);
        let vr = fd.join("node-versions");
        for ver in bounded_subdirs(&vr, max_version_dirs) {
            add(vr.join(&ver).join("installation/bin/pdd"), "fnm", None);
        }
        let ar = fd.join("aliases");
        for alias in bounded_subdirs(&ar, 8) {
            add(ar.join(&alias).join("bin/pdd"), "fnm", None);
        }
    }

    let mut mise_dirs = Vec::new();
    if let Some(v) = env
        .get("MISE_DATA_DIR")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        mise_dirs.push(PathBuf::from(v));
    }
    if !home.is_empty() {
        let p = Path::new(home).join(".local/share/mise");
        if !mise_dirs.contains(&p) {
            mise_dirs.push(p);
        }
    }
    for md in &mise_dirs {
        add(md.join("shims/pdd"), "mise", None);
        let ir = md.join("installs/node");
        for ver in bounded_subdirs(&ir, max_version_dirs) {
            add(ir.join(&ver).join("bin/pdd"), "mise", None);
        }
    }

    let mut asdf_dirs = Vec::new();
    if let Some(v) = env
        .get("ASDF_DATA_DIR")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        asdf_dirs.push(PathBuf::from(v));
    }
    if !home.is_empty() {
        for sub in [".asdf", ".local/share/asdf"] {
            let p = Path::new(home).join(sub);
            if !asdf_dirs.contains(&p) {
                asdf_dirs.push(p);
            }
        }
    }
    for ad in &asdf_dirs {
        add(ad.join("shims/pdd"), "asdf", None);
        let ir = ad.join("installs/nodejs");
        for ver in bounded_subdirs(&ir, max_version_dirs) {
            add(ir.join(&ver).join("bin/pdd"), "asdf", None);
        }
    }

    let mut pnpm_dirs = Vec::new();
    if let Some(v) = env
        .get("PNPM_HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        pnpm_dirs.push(PathBuf::from(v));
    }
    if !home.is_empty() {
        for sub in ["Library/pnpm", ".local/share/pnpm"] {
            let p = Path::new(home).join(sub);
            if !pnpm_dirs.contains(&p) {
                pnpm_dirs.push(p);
            }
        }
    }
    for pd in &pnpm_dirs {
        add(pd.join("pdd"), "pnpm", None);
    }

    if let Some(prefix) = env
        .get("NPM_CONFIG_PREFIX")
        .or_else(|| env.get("npm_config_prefix"))
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        add(Path::new(prefix).join("bin/pdd"), "npm-global", None);
    }
    if !home.is_empty() {
        let h = Path::new(home);
        add(h.join(".npm-global/bin/pdd"), "npm-global", None);
        add(h.join(".yarn/bin/pdd"), "npm-global", None);
        add(
            h.join(".config/yarn/global/node_modules/.bin/pdd"),
            "npm-global",
            None,
        );
        add(h.join(".local/bin/pdd"), "local-bin", None);
    }

    if let Some(v) = env
        .get("CONDA_PREFIX")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        add(Path::new(v).join("bin/pdd"), "conda", None);
    }
    if let Some(v) = env
        .get("VIRTUAL_ENV")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        add(Path::new(v).join("bin/pdd"), "python", None);
    }
    if !home.is_empty() {
        let h = Path::new(home);
        for d in ["miniconda3", "anaconda3", "miniforge3", "mambaforge"] {
            add(h.join(d).join("bin/pdd"), "conda", None);
        }
    }

    let default_sys = vec![
        PathBuf::from("/usr/local/bin/pdd"),
        PathBuf::from("/opt/homebrew/bin/pdd"),
        PathBuf::from("/opt/homebrew/anaconda3/bin/pdd"),
    ];
    let sys_list = system_roots.unwrap_or(&default_sys);
    for sys_path in sys_list {
        let lower = sys_path.to_string_lossy().to_ascii_lowercase();
        let source =
            if lower.contains("anaconda") || lower.contains("miniconda") || lower.contains("conda")
            {
                "conda"
            } else if lower.contains("homebrew") {
                "homebrew"
            } else {
                "npm-global"
            };
        add(sys_path.clone(), source, None);
    }

    entries
}

pub(super) fn maybe_map_manager_shim_to_current(
    bin_path: &Path,
    real_path: &Path,
    current_real: &Path,
    env: &BTreeMap<String, String>,
) -> Option<PathBuf> {
    static MISE_SHIM_RE: OnceLock<Regex> = OnceLock::new();
    static ASDF_SHIM_RE: OnceLock<Regex> = OnceLock::new();

    static PYPI_NATIVE_RE: OnceLock<Regex> = OnceLock::new();

    let norm_bin = norm_path(&bin_path.to_string_lossy());
    let norm_curr = norm_path(&current_real.to_string_lossy());
    let norm_real = norm_path(&real_path.to_string_lossy());

    // A pdd-cli wheel's console script `<prefix>/bin/pdd` (`<prefix>\Scripts\pdd.exe` on Windows)
    // launches `<prefix>/lib/python*/site-packages/pdd_cli/_bin/pdd`: both are this install.
    let pypi_re = PYPI_NATIVE_RE.get_or_init(|| {
        Regex::new(r"(?i)^(.*?)/(?:lib(?:64)?/(?:python|pypy)[^/]*/)?(?:lib/)?(?:site|dist)-packages/pdd_cli/_bin/pdd(?:\.exe)?$")
            .expect("valid regex")
    });
    if let Some(prefix) = pypi_re.captures(&norm_curr).and_then(|c| c.get(1)) {
        let prefix = prefix.as_str();
        let script = norm_real == format!("{prefix}/bin/pdd")
            && read_small_text(real_path, 4096).is_some_and(|t| t.contains("pdd_cli"));
        if script || norm_real.eq_ignore_ascii_case(&format!("{prefix}/Scripts/pdd.exe")) {
            return Some(current_real.to_path_buf());
        }
    }

    let mut mise_roots = Vec::new();
    if let Some(v) = env
        .get("MISE_DATA_DIR")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        mise_roots.push(norm_path(
            &safe_realpath(Path::new(v))
                .unwrap_or_else(|| PathBuf::from(v))
                .to_string_lossy(),
        ));
        mise_roots.push(norm_path(v));
    }
    let mise_re = MISE_SHIM_RE.get_or_init(|| {
        Regex::new(r"(?i)^(.*\/mise)\/shims\/pdd(?:\.(?:cmd|exe))?$").expect("valid regex")
    });
    if let Some(caps) = mise_re.captures(&norm_bin) {
        if let Some(m) = caps.get(1) {
            mise_roots.push(m.as_str().to_string());
        }
    }
    for root in mise_roots {
        if norm_bin.starts_with(&format!("{root}/shims/"))
            && norm_curr.starts_with(&format!("{root}/installs/"))
        {
            let text = read_small_text(real_path, 4096);
            if norm_real.to_ascii_lowercase().ends_with("/mise")
                || text
                    .as_deref()
                    .is_some_and(|t| t.to_ascii_lowercase().contains("mise"))
            {
                return Some(current_real.to_path_buf());
            }
        }
    }

    let mut asdf_roots = Vec::new();
    if let Some(v) = env
        .get("ASDF_DATA_DIR")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        asdf_roots.push(norm_path(
            &safe_realpath(Path::new(v))
                .unwrap_or_else(|| PathBuf::from(v))
                .to_string_lossy(),
        ));
        asdf_roots.push(norm_path(v));
    }
    let asdf_re = ASDF_SHIM_RE.get_or_init(|| {
        Regex::new(r"(?i)^(.*\/\.?asdf)\/shims\/pdd(?:\.(?:cmd|exe))?$").expect("valid regex")
    });
    if let Some(caps) = asdf_re.captures(&norm_bin) {
        if let Some(m) = caps.get(1) {
            asdf_roots.push(m.as_str().to_string());
        }
    }
    for root in asdf_roots {
        if norm_bin.starts_with(&format!("{root}/shims/"))
            && norm_curr.starts_with(&format!("{root}/installs/"))
        {
            let text = read_small_text(real_path, 4096);
            if text
                .as_deref()
                .is_some_and(|t| t.to_ascii_lowercase().contains("asdf"))
            {
                return Some(current_real.to_path_buf());
            }
        }
    }
    None
}

pub(super) fn find_unscoped_npm_pdd(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    paths: &[PathBuf],
) -> (Option<String>, Option<String>) {
    static NM_PDD_RE: OnceLock<Regex> = OnceLock::new();
    let re = NM_PDD_RE
        .get_or_init(|| Regex::new(r"(?i)^(.*\/node_modules\/pdd)(?:\/|$)").expect("valid regex"));
    let mut dirs = HashSet::new();
    for dir in path_list(env, cwd) {
        if let Some(parent) = dir.parent() {
            dirs.insert(parent.join("lib/node_modules/pdd"));
        }
        dirs.insert(dir.join("node_modules/pdd"));
    }
    for p in paths {
        let real = safe_realpath(p).unwrap_or_else(|| p.clone());
        let s = norm_path(&real.to_string_lossy());
        if let Some(caps) = re.captures(&s) {
            if let Some(m) = caps.get(1) {
                dirs.insert(PathBuf::from(m.as_str()));
            }
        }
    }
    let mut foreign = None;
    let mut legacy = None;
    for pkg_dir in dirs {
        if let Some(meta) = read_json_object_quiet(&pkg_dir.join("package.json")) {
            if meta.get("name").and_then(|v| v.as_str()) == Some("pdd") {
                if is_executable_file(&pkg_dir.join("bin/pdd.mjs")) {
                    if legacy.is_none() {
                        legacy = Some(pkg_dir.to_string_lossy().into_owned());
                    }
                } else if foreign.is_none() {
                    foreign = Some(pkg_dir.to_string_lossy().into_owned());
                }
            }
        }
    }
    (foreign, legacy)
}

fn is_executable_metadata(meta: &std::fs::Metadata) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.is_file() && (meta.permissions().mode() & 0o111) != 0
    }
    #[cfg(not(unix))]
    {
        meta.is_file()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn path_list_uses_case_insensitive_path_and_windows_pdd_candidates() {
        let mut env = BTreeMap::new();
        let joined = std::env::join_paths([Path::new("/first/bin"), Path::new("rel/bin")])
            .unwrap()
            .to_string_lossy()
            .into_owned();
        env.insert("Path".to_string(), joined);
        let cwd = Path::new("/work/repo");
        assert_eq!(
            path_list(&env, cwd),
            vec![
                PathBuf::from("/first/bin"),
                PathBuf::from("/work/repo/rel/bin")
            ]
        );
        assert_eq!(
            pdd_bin_names_for_platform(true),
            &["pdd.cmd", "pdd.exe", "pdd"]
        );
        assert_eq!(pdd_bin_names_for_platform(false), &["pdd"]);
    }
}
