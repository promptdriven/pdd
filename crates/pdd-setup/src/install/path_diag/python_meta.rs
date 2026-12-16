// Prompt: prompts/cli/path-diagnostic.prompt.md

use super::super::kind::norm_path;
use pdd_infra::redact::strip_ansi;
use regex::Regex;
use std::cmp::Ordering;
use std::collections::HashSet;
use std::fs::{self, File};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const MAX_METADATA_HEADER_BYTES: u64 = 8192;

fn clean_text(text: &str) -> String {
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
    cleaned.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn read_prefix_text(target: &Path, max_bytes: u64) -> Option<String> {
    let meta = fs::metadata(target).ok()?;
    if !meta.is_file() {
        return None;
    }
    if meta.len() == 0 {
        return Some(String::new());
    }
    let file = File::open(target).ok()?;
    let mut buf = Vec::new();
    file.take(max_bytes).read_to_end(&mut buf).ok()?;
    Some(String::from_utf8_lossy(&buf).into_owned())
}

fn compare_ver_desc(a: &str, b: &str) -> Ordering {
    let pa: Vec<u64> = a
        .trim_start_matches(['v', 'V'])
        .split(['.', '-', '_'])
        .filter_map(|p| p.parse::<u64>().ok())
        .collect();
    let pb: Vec<u64> = b
        .trim_start_matches(['v', 'V'])
        .split(['.', '-', '_'])
        .filter_map(|p| p.parse::<u64>().ok())
        .collect();
    let max_len = pa.len().max(pb.len());
    for i in 0..max_len {
        let na = pa.get(i).copied().unwrap_or(0);
        let nb = pb.get(i).copied().unwrap_or(0);
        if na != nb {
            return nb.cmp(&na);
        }
    }
    b.cmp(a)
}

pub(super) fn parse_dist_info_version(text: &str) -> Option<String> {
    if text.is_empty() {
        return None;
    }
    let normalized = text.strip_prefix('\u{feff}').unwrap_or(text);
    if normalized.starts_with('\n') || normalized.starts_with("\r\n") {
        return None;
    }
    static HEADER_SPLIT_RE: OnceLock<Regex> = OnceLock::new();
    static VERSION_RE: OnceLock<Regex> = OnceLock::new();
    let split_re =
        HEADER_SPLIT_RE.get_or_init(|| Regex::new(r"\r?\n\r?\n").expect("valid header split re"));
    let ver_re =
        VERSION_RE.get_or_init(|| Regex::new(r"(?i)^Version:\s*(.+?)\s*$").expect("valid ver re"));
    let header_block = split_re.splitn(normalized, 2).next().unwrap_or("");
    for line in header_block.lines() {
        if let Some(caps) = ver_re.captures(line) {
            if let Some(m) = caps.get(1) {
                let cleaned = clean_text(m.as_str());
                if !cleaned.is_empty() {
                    return Some(cleaned);
                }
            }
        }
    }
    None
}

pub(super) fn extract_python_shebang_prefix(real_path: &Path) -> Option<String> {
    static BIN_SH_RE: OnceLock<Regex> = OnceLock::new();
    static EXEC_RE: OnceLock<Regex> = OnceLock::new();
    static DIRECT_RE: OnceLock<Regex> = OnceLock::new();
    static ABS_RE: OnceLock<Regex> = OnceLock::new();
    static ENV_RE: OnceLock<Regex> = OnceLock::new();
    static PY_BIN_RE: OnceLock<Regex> = OnceLock::new();

    let head = read_prefix_text(real_path, 2048)?;
    let lines: Vec<&str> = head
        .split('\n')
        .take(4)
        .map(|l| l.trim_end_matches('\r'))
        .collect();
    let first = lines.first().copied().unwrap_or("");

    let bin_sh_re = BIN_SH_RE.get_or_init(|| Regex::new(r"^#!\s*/bin/sh\b").expect("valid regex"));
    let exec_re = EXEC_RE.get_or_init(|| {
        Regex::new(r#"^'''exec'\s+(?:'([^']+)'|"([^"]+)"|([^\s'"]+))(?:\s|$)"#)
            .expect("valid regex")
    });
    let direct_re = DIRECT_RE.get_or_init(|| {
        Regex::new(r#"^#!\s*(?:"([^"]+)"|'([^']+)'|([^\s#]+))(?:\s|$)"#).expect("valid regex")
    });

    let raw_interp = if bin_sh_re.is_match(first) {
        let second = lines.get(1).copied().unwrap_or("").trim();
        exec_re.captures(second).and_then(|c| {
            c.get(1)
                .or_else(|| c.get(2))
                .or_else(|| c.get(3))
                .map(|m| m.as_str())
        })
    } else {
        direct_re.captures(first).and_then(|c| {
            c.get(1)
                .or_else(|| c.get(2))
                .or_else(|| c.get(3))
                .map(|m| m.as_str())
        })
    }?;

    let abs_re = ABS_RE.get_or_init(|| Regex::new(r"^(?:/|[A-Za-z]:[\\/])").expect("valid regex"));
    if !abs_re.is_match(raw_interp) {
        return None;
    }
    let env_re = ENV_RE.get_or_init(|| Regex::new(r"(?i)(?:^|[\\/])env$").expect("valid regex"));
    if env_re.is_match(raw_interp) {
        return None;
    }
    let py_bin_re = PY_BIN_RE.get_or_init(|| {
        Regex::new(r"(?i)(?:^|[\\/])(?:python|pypy)[\d.t]*(?:\.exe)?$").expect("valid regex")
    });
    if !py_bin_re.is_match(raw_interp) {
        return None;
    }
    let interp_norm = raw_interp.replace('\\', "/");
    let interp_norm = interp_norm.trim_end_matches('/');
    let last_slash = interp_norm.rfind('/')?;
    if last_slash == 0 {
        return None;
    }
    let prev_slash = interp_norm[..last_slash].rfind('/')?;
    let interp_dir_base = interp_norm[prev_slash + 1..last_slash].to_ascii_lowercase();
    if interp_dir_base != "bin" && interp_dir_base != "scripts" {
        return None;
    }
    if prev_slash == 0 {
        return None;
    }
    let prefix = &raw_interp[..prev_slash];
    if prefix.is_empty() {
        None
    } else {
        Some(prefix.to_string())
    }
}

fn find_dist_info_version_in_prefix(prefix: &Path) -> Option<String> {
    static PY_DIR_RE: OnceLock<Regex> = OnceLock::new();
    static DIST_INFO_RE: OnceLock<Regex> = OnceLock::new();
    let py_dir_re = PY_DIR_RE
        .get_or_init(|| Regex::new(r"(?i)^(?:python|pypy)(?:[\d.t]*)?$").expect("valid regex"));
    let dist_re = DIST_INFO_RE
        .get_or_init(|| Regex::new(r"(?i)^pdd[_-]cli-.+\.dist-info$").expect("valid regex"));

    let mut site_dirs = Vec::new();
    let mut seen = HashSet::new();
    let mut push_site = |dir: PathBuf| {
        let key = norm_path(&dir.to_string_lossy());
        if seen.insert(key) {
            site_dirs.push(dir);
        }
    };

    for lib_name in ["lib", "lib64"] {
        let lib_dir = prefix.join(lib_name);
        let Ok(entries) = fs::read_dir(&lib_dir) else {
            continue;
        };
        let mut py_dirs: Vec<String> = entries
            .flatten()
            .filter_map(|e| e.file_name().into_string().ok())
            .filter(|name| py_dir_re.is_match(name))
            .collect();
        py_dirs.sort_by(|a, b| compare_ver_desc(strip_py_prefix(a), strip_py_prefix(b)));
        for py_dir in py_dirs.into_iter().take(16) {
            push_site(lib_dir.join(&py_dir).join("site-packages"));
            push_site(lib_dir.join(&py_dir).join("dist-packages"));
        }
    }
    push_site(prefix.join("Lib").join("site-packages"));

    for site_dir in site_dirs {
        let Ok(entries) = fs::read_dir(&site_dir) else {
            continue;
        };
        let mut dist_infos: Vec<String> = entries
            .flatten()
            .filter_map(|e| e.file_name().into_string().ok())
            .filter(|name| dist_re.is_match(name))
            .collect();
        dist_infos.sort_by(|a, b| compare_ver_desc(strip_dist_info_ver(a), strip_dist_info_ver(b)));
        for dir_name in dist_infos.into_iter().take(8) {
            if let Some(raw) = read_prefix_text(
                &site_dir.join(&dir_name).join("METADATA"),
                MAX_METADATA_HEADER_BYTES,
            ) {
                if let Some(version) = parse_dist_info_version(&raw) {
                    return Some(version);
                }
            }
        }
    }
    None
}

fn strip_py_prefix(name: &str) -> &str {
    let lower = name.to_ascii_lowercase();
    if lower.starts_with("python") {
        &name[6..]
    } else if lower.starts_with("pypy") {
        &name[4..]
    } else {
        name
    }
}

fn strip_dist_info_ver(name: &str) -> &str {
    let without_prefix = if name.len() >= 8 { &name[8..] } else { name };
    if without_prefix.len() >= 10 {
        &without_prefix[..without_prefix.len() - 10]
    } else {
        without_prefix
    }
}

fn prefix_of_bin(target: &Path) -> Option<String> {
    let parent = target.parent()?;
    let base = parent
        .file_name()
        .map(|s| s.to_string_lossy().to_ascii_lowercase())
        .unwrap_or_default();
    let chosen = if base == "bin" || base == "scripts" {
        parent.parent().unwrap_or(parent)
    } else {
        parent
    };
    Some(chosen.to_string_lossy().into_owned())
}

fn is_system_prefix(prefix: &str) -> bool {
    let norm = norm_path(prefix);
    norm == "/" || norm == "/usr" || norm == "/usr/local"
}

pub(super) fn inspect_python_pdd_install(
    bin_path: &Path,
    real_path: &Path,
) -> (Option<String>, Option<String>) {
    let real_prefix = prefix_of_bin(real_path);
    let bin_prefix = prefix_of_bin(bin_path);
    let shebang_prefix = extract_python_shebang_prefix(real_path);

    let mut candidates: Vec<String> = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();
    let mut push_prefix = |dir: Option<&str>| {
        let Some(d) = dir.filter(|s| !s.is_empty()) else {
            return;
        };
        let key = norm_path(d);
        if !key.is_empty() && seen.insert(key) {
            candidates.push(d.to_string());
        }
    };

    if norm_path(&real_path.to_string_lossy()) != norm_path(&bin_path.to_string_lossy()) {
        push_prefix(real_prefix.as_deref());
        push_prefix(shebang_prefix.as_deref());
        push_prefix(bin_prefix.as_deref());
    } else if shebang_prefix
        .as_deref()
        .is_some_and(|p| !is_system_prefix(p))
    {
        push_prefix(shebang_prefix.as_deref());
        push_prefix(real_prefix.as_deref());
    } else {
        push_prefix(real_prefix.as_deref());
        push_prefix(shebang_prefix.as_deref());
    }

    for prefix in &candidates {
        if let Some(version) = find_dist_info_version_in_prefix(Path::new(prefix)) {
            return (Some(prefix.clone()), Some(version));
        }
    }
    (candidates.into_iter().next().or(real_prefix), None)
}
