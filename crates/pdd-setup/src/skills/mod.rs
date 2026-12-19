// Prompt: prompts/cli/skills-install.prompt.md

pub(crate) mod bundled;
pub mod roots;

use crate::install::path_diag::shorten_home_path;
pub use bundled::{BUNDLED_VERSION, PDD_SKILL_NAMES, RETIRED_SKILL_NAMES};
pub(crate) use roots::{
    canonical_path, canonical_user_skill_roots, default_primary_skill_root,
    is_project_skill_folder, project_skill_roots,
};
pub use roots::{
    has_antigravity_install, has_claude_code_install, parse_abs_env_path, resolve_claude_base,
    user_skill_root_paths, user_skill_roots, InstallPolicy, ProjectSkillRoot, SkillAgent,
    UserSkillRoot,
};

use bundled::{
    digest_dir, load_bundled_skills, read_package_version, write_skill_payload, BundledSkill,
};
use pdd_infra::fs_safe::{
    remove_symlink_cross_platform, resolve_pdd_state_base, write_atomic_private,
};
use pdd_infra::path::display_path;
use regex::Regex;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

pub(crate) const SKILL_MARKER: &str = ".pdd-skill.json";
pub(crate) const CUSTOM_SKILLS_DIRS_FILE: &str = "custom-skills-dirs.json";
const MAX_PLUGIN_CONFIG_BYTES: u64 = 2 * 1024 * 1024;

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StaleSkillEntry {
    pub name: String,
    pub state: String,
    pub version: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RetiredSkillEntry {
    pub name: String,
    pub kind: String,
    pub version: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct NewerSkillEntry {
    pub name: String,
    pub path: PathBuf,
    pub installed_version: String,
    pub cli_version: String,
}

#[derive(Debug, Clone)]
pub struct AgentSkillSetupResult {
    pub agent: String,
    pub root: PathBuf,
    pub found: Option<PathBuf>,
    pub plugin_managed: bool,
    pub stale: Option<String>,
    pub stale_skills: Vec<StaleSkillEntry>,
    pub newer_skills: Vec<NewerSkillEntry>,
    pub collisions: Vec<PathBuf>,
    pub installed: Vec<PathBuf>,
    pub updated: Vec<PathBuf>,
    pub removed: Vec<PathBuf>,
    pub error: Option<String>,
}

#[derive(Debug, Clone)]
pub struct SkillDiscoveryRow {
    pub agent: String,
    pub scope: Option<String>,
    pub root: Option<PathBuf>,
    pub found: Option<PathBuf>,
    pub stale: Option<String>,
    pub stale_skills: Vec<StaleSkillEntry>,
    pub retired_skills: Vec<RetiredSkillEntry>,
}

#[derive(Debug, Clone)]
pub struct SetupSkillsOptions<'a> {
    pub package_root: Option<&'a Path>,
    pub cwd: &'a Path,
    pub home: &'a Path,
    pub claude_config_dir: Option<&'a Path>,
    pub codex_home: Option<&'a Path>,
    pub skills_dir: Option<&'a str>,
    pub env: &'a BTreeMap<String, String>,
}

#[derive(Debug, Clone)]
pub struct SyncSkillsOptions<'a> {
    pub package_root: Option<&'a Path>,
    pub home: &'a Path,
    pub claude_config_dir: Option<&'a Path>,
    pub codex_home: Option<&'a Path>,
    pub state_root: Option<&'a Path>,
    pub env: &'a BTreeMap<String, String>,
    pub force: bool,
}

#[derive(Debug, Clone)]
pub struct SyncSkillsOutcome {
    pub updated: Vec<PathBuf>,
    pub updated_instructions: Vec<PathBuf>,
    pub errors: Vec<(PathBuf, String)>,
    pub newer_skills: Vec<NewerSkillEntry>,
    pub warnings: Vec<String>,
}

fn sync_refresh_global_blocks(
    opts: &SyncSkillsOptions<'_>,
    home_opt: Option<&str>,
    warnings: &mut Vec<String>,
) -> Vec<PathBuf> {
    let mut env_copy = opts.env.clone();
    if let Some(cc) = opts.claude_config_dir {
        env_copy.insert(
            "CLAUDE_CONFIG_DIR".to_string(),
            cc.to_string_lossy().into_owned(),
        );
    }
    if let Some(ch) = opts.codex_home {
        env_copy.insert("CODEX_HOME".to_string(), ch.to_string_lossy().into_owned());
    }
    let outcome = crate::project::refresh_existing_global_pdd_blocks(opts.home, &env_copy);
    for err in outcome.errors {
        let shown = shorten_home_path(&err.path.to_string_lossy(), home_opt);
        warnings.push(format!("Warning: {shown}: {} ({})", err.reason, err.fix));
    }
    outcome.updated_files
}

struct RetiredCtx {
    known_agent_roots: Vec<PathBuf>,
    project_roots: Option<Vec<PathBuf>>,
    home: Option<PathBuf>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CopyState {
    Missing,
    Update,
    Keep,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RetiredKind {
    Dir,
    Symlink,
}

fn parse_semver(version: &str) -> ([u64; 3], Option<&str>) {
    let without_build = version.split('+').next().unwrap_or(version).trim();
    let (core, pre) = match without_build.split_once('-') {
        Some((c, p)) if !p.is_empty() => (c, Some(p)),
        _ => (without_build, None),
    };
    let mut parts = [0u64; 3];
    for (idx, seg) in core.split('.').take(3).enumerate() {
        let digits: String = seg.chars().take_while(|c| c.is_ascii_digit()).collect();
        parts[idx] = digits.parse().unwrap_or(0);
    }
    (parts, pre)
}

fn compare_prerelease(a: &str, b: &str) -> std::cmp::Ordering {
    let mut ai = a.split('.');
    let mut bi = b.split('.');
    loop {
        match (ai.next(), bi.next()) {
            (None, None) => return std::cmp::Ordering::Equal,
            (None, Some(_)) => return std::cmp::Ordering::Less,
            (Some(_), None) => return std::cmp::Ordering::Greater,
            (Some(sa), Some(sb)) => {
                let a_num = !sa.is_empty() && sa.bytes().all(|c| c.is_ascii_digit());
                let b_num = !sb.is_empty() && sb.bytes().all(|c| c.is_ascii_digit());
                let ord = match (a_num, b_num) {
                    (true, true) => {
                        let na = sa.parse::<u128>().unwrap_or(0);
                        let nb = sb.parse::<u128>().unwrap_or(0);
                        na.cmp(&nb)
                    }
                    (true, false) => std::cmp::Ordering::Less,
                    (false, true) => std::cmp::Ordering::Greater,
                    (false, false) => sa.cmp(sb),
                };
                if ord != std::cmp::Ordering::Equal {
                    return ord;
                }
            }
        }
    }
}

pub(crate) fn compare_versions(a: &str, b: &str) -> std::cmp::Ordering {
    let (pa, pre_a) = parse_semver(a);
    let (pb, pre_b) = parse_semver(b);
    match pa.cmp(&pb) {
        std::cmp::Ordering::Equal => match (pre_a, pre_b) {
            (None, None) => std::cmp::Ordering::Equal,
            (None, Some(_)) => std::cmp::Ordering::Greater,
            (Some(_), None) => std::cmp::Ordering::Less,
            (Some(sa), Some(sb)) => compare_prerelease(sa, sb),
        },
        other => other,
    }
}

fn has_git_dir(dir: &Path) -> bool {
    dir.join(".git").exists()
}

pub(crate) fn is_inside_git_checkout(target_path: &Path, home: Option<&Path>) -> bool {
    let stop_at = home.map(canonical_path);
    let mut cur = target_path.to_path_buf();
    for _ in 0..64 {
        let canon = canonical_path(&cur);
        if stop_at.as_ref().is_some_and(|h| *h == canon) {
            return false;
        }
        if has_git_dir(&canon) {
            return true;
        }
        let Some(parent) = canon.parent() else { break };
        if parent == canon {
            break;
        }
        cur = parent.to_path_buf();
    }
    false
}

pub(crate) fn is_inside_any_root(target_path: &Path, roots: &[PathBuf]) -> bool {
    let canon_target = canonical_path(target_path);
    for root in roots {
        let canon_root = canonical_path(root);
        if let Ok(rel) = canon_target.strip_prefix(&canon_root) {
            if !rel.as_os_str().is_empty() {
                return true;
            }
        }
    }
    false
}

pub(crate) fn is_strict_semver(v: &str) -> bool {
    static STRICT_SEMVER_RE: OnceLock<Regex> = OnceLock::new();
    let re = STRICT_SEMVER_RE.get_or_init(|| {
        Regex::new(r"^\d+\.\d+\.\d+(?:-[0-9A-Za-z.-]+)?(?:\+[0-9A-Za-z.-]+)?$").expect("regex")
    });
    re.is_match(v)
}

fn parse_frontmatter_version_str(text: &str) -> Option<String> {
    static FM_RE: OnceLock<Regex> = OnceLock::new();
    static LINE_RE: OnceLock<Regex> = OnceLock::new();
    let fm_re =
        FM_RE.get_or_init(|| Regex::new(r"(?s)^---\r?\n(.*?)\r?\n---(?:\r?\n|$)").expect("regex"));
    let fm = fm_re.captures(text)?.get(1)?.as_str();
    let line_re =
        LINE_RE.get_or_init(|| Regex::new(r"(?m)^\s*pdd-skills:\s*(.*)$").expect("regex"));
    let raw = line_re.captures(fm)?.get(1)?.as_str().trim();
    let scalar = if let Some(rest) = raw.strip_prefix('"') {
        let (quoted, trailing) = rest.split_once('"')?;
        let trailing = trailing.trim();
        if !trailing.is_empty() && !trailing.starts_with('#') {
            return None;
        }
        quoted.trim()
    } else if let Some(rest) = raw.strip_prefix('\'') {
        let (quoted, trailing) = rest.split_once('\'')?;
        let trailing = trailing.trim();
        if !trailing.is_empty() && !trailing.starts_with('#') {
            return None;
        }
        quoted.trim()
    } else {
        let without_comment = match raw.find(" #").or_else(|| raw.find("\t#")) {
            Some(idx) => &raw[..idx],
            None => raw,
        };
        without_comment.trim()
    };
    is_strict_semver(scalar).then(|| scalar.to_string())
}

pub(crate) fn skill_frontmatter_version(dir: &Path) -> Option<String> {
    let skill_file = dir.join("SKILL.md");
    let meta = fs::symlink_metadata(&skill_file).ok()?;
    if !meta.file_type().is_file() {
        return None;
    }
    let text = fs::read_to_string(&skill_file).ok()?;
    parse_frontmatter_version_str(&text)
}

fn bundled_skill_frontmatter_version(skill: &BundledSkill) -> Option<String> {
    match &skill.payload {
        bundled::SkillPayload::DiskDir(dir) => skill_frontmatter_version(dir),
        bundled::SkillPayload::Embedded(entries) => entries
            .iter()
            .find(|(rel, _)| *rel == "SKILL.md")
            .and_then(|(_, bytes)| std::str::from_utf8(bytes).ok())
            .and_then(parse_frontmatter_version_str),
    }
}

fn has_marker_file(dir: &Path) -> Result<bool, String> {
    match fs::symlink_metadata(dir.join(SKILL_MARKER)) {
        Ok(m) => Ok(m.file_type().is_file()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(format!("lstat {}: {e}", dir.join(SKILL_MARKER).display())),
    }
}

fn marker_version(dir: &Path) -> Option<String> {
    let marker = dir.join(SKILL_MARKER);
    if !fs::symlink_metadata(&marker).ok()?.file_type().is_file() {
        return None;
    }
    let parsed: Value = serde_json::from_str(&fs::read_to_string(&marker).ok()?).ok()?;
    parsed
        .get("version")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .map(String::from)
}

pub(crate) fn pdd_managed(dest: &Path) -> Result<bool, String> {
    let info = match fs::symlink_metadata(dest) {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(format!("lstat {}: {e}", dest.display())),
    };
    if !info.file_type().is_dir() || has_git_dir(dest) {
        return Ok(false);
    }
    if has_marker_file(dest)? {
        return Ok(true);
    }
    Ok(skill_frontmatter_version(dest).is_some())
}

pub(crate) fn installed_newer_skill_version(dest: &Path, cli_version: &str) -> Option<String> {
    let info = fs::symlink_metadata(dest).ok()?;
    if !info.file_type().is_dir() || has_git_dir(dest) {
        return None;
    }
    let marker_ver = if has_marker_file(dest).unwrap_or(false) {
        marker_version(dest)
    } else {
        None
    };
    let frontmatter_ver = skill_frontmatter_version(dest);
    [marker_ver, frontmatter_ver]
        .into_iter()
        .flatten()
        .filter(|v| is_strict_semver(v))
        .filter(|v| compare_versions(v, cli_version) == std::cmp::Ordering::Greater)
        .max_by(|a, b| compare_versions(a, b))
}

pub fn format_cli_skill_skew_warnings(
    entries: &[NewerSkillEntry],
    home: Option<&str>,
) -> Vec<String> {
    struct SkewGroup {
        cli_version: String,
        installed_version: String,
        skill_names: Vec<String>,
        roots: Vec<String>,
        seen_roots: HashSet<PathBuf>,
    }

    let mut groups: Vec<SkewGroup> = Vec::new();
    for entry in entries {
        let root_dir = entry.path.parent().unwrap_or(&entry.path);
        let canon_root = canonical_path(root_dir);
        let shown_root = display_path(&root_dir.to_string_lossy(), home);

        let group = if let Some(existing) = groups.iter_mut().find(|g| {
            g.cli_version == entry.cli_version && g.installed_version == entry.installed_version
        }) {
            existing
        } else {
            groups.push(SkewGroup {
                cli_version: entry.cli_version.clone(),
                installed_version: entry.installed_version.clone(),
                skill_names: Vec::new(),
                roots: Vec::new(),
                seen_roots: HashSet::new(),
            });
            groups.last_mut().expect("pushed group")
        };

        if !group.skill_names.iter().any(|n| n == &entry.name) {
            group.skill_names.push(entry.name.clone());
        }
        if group.seen_roots.insert(canon_root) {
            group.roots.push(shown_root);
        }
    }

    groups
        .into_iter()
        .map(|g| {
            let skill_noun = if g.skill_names.len() == 1 {
                "skill"
            } else {
                "skills"
            };
            format!(
                "Warning: pdd CLI {} is older than installed PDD {skill_noun} {} ({}) in {} (kept untouched to avoid downgrade). Run `pdd update` to update the CLI.",
                g.cli_version,
                g.skill_names.join(", "),
                g.installed_version,
                g.roots.join(", ")
            )
        })
        .collect()
}

fn copy_state(
    dest: &Path,
    version: &str,
    sum: &str,
    bundled_fm_ver: Option<&str>,
) -> Result<CopyState, String> {
    let info = match fs::symlink_metadata(dest) {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(CopyState::Missing),
        Err(e) => return Err(format!("lstat {}: {e}", dest.display())),
    };
    if !info.file_type().is_dir() || has_git_dir(dest) {
        return Ok(CopyState::Keep);
    }
    let effective_floor = match bundled_fm_ver {
        Some(bfv)
            if is_strict_semver(bfv)
                && compare_versions(bfv, version) == std::cmp::Ordering::Greater =>
        {
            bfv
        }
        _ => version,
    };
    if installed_newer_skill_version(dest, effective_floor).is_some() {
        return Ok(CopyState::Keep);
    }
    if has_marker_file(dest)? {
        let frontmatter_ver = skill_frontmatter_version(dest);
        let Ok(raw) = fs::read_to_string(dest.join(SKILL_MARKER)) else {
            if frontmatter_ver
                .as_deref()
                .is_some_and(|fv| compare_versions(fv, version) == std::cmp::Ordering::Greater)
            {
                return Ok(CopyState::Keep);
            }
            return Ok(CopyState::Update);
        };
        let Ok(marker) = serde_json::from_str::<Value>(&raw) else {
            if frontmatter_ver
                .as_deref()
                .is_some_and(|fv| compare_versions(fv, version) == std::cmp::Ordering::Greater)
            {
                return Ok(CopyState::Keep);
            }
            return Ok(CopyState::Update);
        };
        let mver = marker
            .get("version")
            .and_then(Value::as_str)
            .filter(|s| !s.trim().is_empty())
            .or(frontmatter_ver.as_deref())
            .unwrap_or("");
        let mdig = marker.get("digest").and_then(Value::as_str).unwrap_or("");
        let ord = compare_versions(mver, version);
        return Ok(
            if ord == std::cmp::Ordering::Less || (ord == std::cmp::Ordering::Equal && mdig != sum)
            {
                CopyState::Update
            } else {
                CopyState::Keep
            },
        );
    }
    let Some(tagged) = skill_frontmatter_version(dest) else {
        return Ok(CopyState::Keep);
    };
    match compare_versions(&tagged, version) {
        std::cmp::Ordering::Greater => Ok(CopyState::Keep),
        std::cmp::Ordering::Less => Ok(CopyState::Update),
        std::cmp::Ordering::Equal => match digest_dir(dest) {
            Ok(d) if d == sum => Ok(CopyState::Keep),
            _ => Ok(CopyState::Update),
        },
    }
}

fn retired_entry_kind(dest: &Path, ctx: &RetiredCtx) -> Result<Option<RetiredKind>, String> {
    let info = match fs::symlink_metadata(dest) {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("lstat {}: {e}", dest.display())),
    };
    if info.file_type().is_symlink() {
        let target_stat = match fs::metadata(dest) {
            Ok(m) => m,
            Err(e)
                if matches!(
                    e.kind(),
                    std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
                ) =>
            {
                if let Ok(link_target) = fs::read_link(dest) {
                    let lexical = if link_target.is_absolute() {
                        link_target
                    } else {
                        dest.parent()
                            .unwrap_or_else(|| Path::new("."))
                            .join(link_target)
                    };
                    if is_inside_git_checkout(&lexical, ctx.home.as_deref()) {
                        return Ok(None);
                    }
                }
                return Ok(Some(RetiredKind::Symlink));
            }
            Err(_) => return Ok(None),
        };
        let Ok(resolved_target) = fs::canonicalize(dest) else {
            return Ok(None);
        };
        let in_project_disc = ctx
            .project_roots
            .as_ref()
            .is_some_and(|roots| is_inside_any_root(&resolved_target, roots));
        if !in_project_disc && is_inside_git_checkout(&resolved_target, ctx.home.as_deref()) {
            return Ok(None);
        }
        if target_stat.is_dir()
            && is_inside_any_root(&resolved_target, &ctx.known_agent_roots)
            && pdd_managed(&resolved_target).unwrap_or(false)
        {
            return Ok(Some(RetiredKind::Symlink));
        }
        return Ok(None);
    }
    if info.file_type().is_dir() && pdd_managed(dest)? {
        return Ok(Some(RetiredKind::Dir));
    }
    Ok(None)
}

fn copy_skill(skill: &BundledSkill, parent: &Path, version: &str) -> Result<PathBuf, String> {
    let dest = parent.join(&skill.name);
    let staging = parent.join(format!(
        ".{}.pdd-install-{}",
        skill.name,
        std::process::id()
    ));
    let backup = parent.join(format!(".{}.pdd-backup-{}", skill.name, std::process::id()));
    fs::create_dir_all(parent).map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
    let mut moved_backup = false;
    let res = (|| -> Result<(), String> {
        let _ = fs::remove_dir_all(&staging);
        let _ = fs::remove_dir_all(&backup);
        write_skill_payload(&skill.payload, &staging)?;
        let marker_json = serde_json::json!({
            "package": "pdd",
            "version": version,
            "digest": skill.digest,
        });
        fs::write(staging.join(SKILL_MARKER), format!("{marker_json}\n"))
            .map_err(|e| format!("write marker: {e}"))?;
        if fs::symlink_metadata(&dest).is_ok() {
            fs::rename(&dest, &backup).map_err(|e| format!("backup {}: {e}", dest.display()))?;
            moved_backup = true;
        }
        fs::rename(&staging, &dest).map_err(|e| format!("install {}: {e}", dest.display()))?;
        if moved_backup {
            let _ = fs::remove_dir_all(&backup);
        }
        Ok(())
    })();
    if res.is_err() {
        if moved_backup && !dest.exists() && backup.exists() {
            let _ = fs::rename(&backup, &dest);
        }
        let _ = fs::remove_dir_all(&staging);
        res?;
    } else {
        let _ = fs::remove_dir_all(&staging);
    }
    Ok(dest)
}

fn found_state(dir: &Path, version: &str, sum: &str) -> Option<(String, Option<String>)> {
    if installed_newer_skill_version(dir, version).is_some() {
        return None;
    }
    match fs::read_to_string(dir.join(SKILL_MARKER)) {
        Ok(text) => {
            let frontmatter_ver = skill_frontmatter_version(dir);
            let Ok(marker) = serde_json::from_str::<Value>(&text) else {
                if frontmatter_ver
                    .as_deref()
                    .is_some_and(|fv| compare_versions(fv, version) == std::cmp::Ordering::Greater)
                {
                    return None;
                }
                return Some(("differs".to_string(), frontmatter_ver));
            };
            let mver = marker
                .get("version")
                .and_then(Value::as_str)
                .filter(|s| !s.trim().is_empty())
                .or(frontmatter_ver.as_deref());
            let mdig = marker.get("digest").and_then(Value::as_str).unwrap_or("");
            let ord = compare_versions(mver.unwrap_or(""), version);
            if ord == std::cmp::Ordering::Less {
                Some(("older".to_string(), mver.map(String::from)))
            } else if ord == std::cmp::Ordering::Equal && mdig != sum {
                Some(("differs".to_string(), mver.map(String::from)))
            } else {
                None
            }
        }
        Err(_) => {
            if let Ok(d) = digest_dir(dir) {
                if d == sum {
                    return None;
                }
                let line = skill_frontmatter_version(dir);
                let ord = match line.as_deref() {
                    Some(v) => compare_versions(v, version),
                    None => std::cmp::Ordering::Less,
                };
                if ord != std::cmp::Ordering::Greater {
                    let state = if ord == std::cmp::Ordering::Less {
                        "older"
                    } else {
                        "differs"
                    };
                    return Some((state.to_string(), line));
                }
            }
            None
        }
    }
}

pub(crate) fn has_skill(folder: &Path, name: &str) -> bool {
    fs::metadata(folder.join(name).join("SKILL.md"))
        .map(|m| m.is_file())
        .unwrap_or(false)
}

fn is_pdd_skill_copy(dest: &Path, digest: &str) -> bool {
    has_marker_file(dest).unwrap_or(false)
        || skill_frontmatter_version(dest).is_some()
        || digest_dir(dest).is_ok_and(|d| d == digest)
}

fn is_unmarked_skill_collision(dest: &Path, digest: &str) -> bool {
    fs::symlink_metadata(dest).is_ok() && !is_pdd_skill_copy(dest, digest)
}

fn env_get_case_insensitive<'a>(env: &'a BTreeMap<String, String>, key: &str) -> Option<&'a str> {
    env.get(key)
        .or_else(|| {
            env.iter()
                .find(|(k, _)| k.eq_ignore_ascii_case(key))
                .map(|(_, v)| v)
        })
        .map(String::as_str)
}

fn parse_windows_pathext(pathext: Option<&str>) -> Vec<String> {
    let mut exts: Vec<String> = Vec::new();
    let push_ext = |exts: &mut Vec<String>, raw: &str| {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return;
        }
        let with_dot = if trimmed.starts_with('.') {
            trimmed.to_string()
        } else {
            format!(".{trimmed}")
        };
        if !exts.iter().any(|e| e.eq_ignore_ascii_case(&with_dot)) {
            exts.push(with_dot);
        }
    };
    if let Some(raw) = pathext.map(str::trim).filter(|s| !s.is_empty()) {
        for part in raw.split(';') {
            push_ext(&mut exts, part);
        }
    }
    if exts.is_empty() {
        for fallback in [".EXE", ".CMD", ".BAT", ".COM"] {
            push_ext(&mut exts, fallback);
        }
    }
    exts
}

pub(crate) fn find_executable_in_dir(
    folder: &Path,
    name: &str,
    pathext: Option<&str>,
    windows_exts: bool,
) -> Option<PathBuf> {
    if !windows_exts {
        let full = folder.join(name);
        if let Ok(meta) = fs::metadata(&full) {
            if is_executable_metadata(&meta) {
                return Some(full);
            }
        }
        return None;
    }

    let exts = parse_windows_pathext(pathext);
    let has_known_ext = Path::new(name)
        .extension()
        .and_then(|e| e.to_str())
        .is_some_and(|ext| {
            let dotted = format!(".{ext}");
            exts.iter().any(|known| known.eq_ignore_ascii_case(&dotted))
        });

    let mut candidates = Vec::new();
    if has_known_ext {
        candidates.push(name.to_string());
    } else {
        for ext in &exts {
            candidates.push(format!("{name}{ext}"));
            let lower = ext.to_ascii_lowercase();
            if lower != *ext {
                candidates.push(format!("{name}{lower}"));
            }
        }
        if Path::new(name).extension().is_some() {
            candidates.push(name.to_string());
        }
    }

    for candidate in candidates {
        let full = folder.join(&candidate);
        if let Ok(meta) = fs::metadata(&full) {
            if meta.is_file() {
                return Some(full);
            }
        }
    }
    None
}

pub(crate) fn find_executable_on_path(
    name: &str,
    env: &BTreeMap<String, String>,
) -> Option<PathBuf> {
    let path_val = env_get_case_insensitive(env, "PATH")?;
    let pathext = env_get_case_insensitive(env, "PATHEXT");
    for folder in std::env::split_paths(path_val) {
        if folder.as_os_str().is_empty() {
            continue;
        }
        if let Some(found) = find_executable_in_dir(&folder, name, pathext, cfg!(windows)) {
            return Some(found);
        }
    }
    None
}

pub(crate) fn executable_on_path(name: &str, env: &BTreeMap<String, String>) -> bool {
    find_executable_on_path(name, env).is_some()
}

pub fn has_claude_plugin_install(home: &Path, claude_config_dir: Option<&Path>) -> Option<PathBuf> {
    static KEY_RE: OnceLock<Regex> = OnceLock::new();
    let claude_base = resolve_claude_base(home, claude_config_dir)?;
    let plugins_file = claude_base.join("plugins").join("installed_plugins.json");
    let meta = fs::metadata(&plugins_file).ok()?;
    if !meta.is_file() || meta.len() > MAX_PLUGIN_CONFIG_BYTES {
        return None;
    }
    let raw = fs::read_to_string(&plugins_file).ok()?;
    let parsed: Value = serde_json::from_str(&raw).ok()?;
    if !parsed.is_object() && !parsed.is_array() {
        return None;
    }
    let key_re = KEY_RE
        .get_or_init(|| Regex::new(r"(?i)^(?:pdd(?:@|$)|promptdriven/pdd(?:@|$))").expect("regex"));
    let entries = parsed
        .as_object()
        .and_then(|o| o.get("plugins"))
        .filter(|v| v.is_object() || v.is_array())
        .unwrap_or(&parsed);
    if let Some(arr) = entries.as_array() {
        for item in arr {
            let id = item
                .get("name")
                .or_else(|| item.get("id"))
                .or_else(|| item.get("plugin"))
                .or_else(|| item.get("repository"))
                .and_then(Value::as_str)
                .unwrap_or("");
            if key_re.is_match(id) {
                return Some(
                    item.get("installPath")
                        .and_then(Value::as_str)
                        .map(PathBuf::from)
                        .unwrap_or(plugins_file),
                );
            }
        }
        return None;
    }
    if let Some(obj) = entries.as_object() {
        for (key, val) in obj {
            if !key_re.is_match(key) {
                continue;
            }
            if let Some(arr) = val.as_array() {
                if let Some(first) = arr.first() {
                    return Some(
                        first
                            .get("installPath")
                            .and_then(Value::as_str)
                            .map(PathBuf::from)
                            .unwrap_or(plugins_file),
                    );
                }
            } else if let Some(map) = val.as_object() {
                return Some(
                    map.get("installPath")
                        .and_then(Value::as_str)
                        .map(PathBuf::from)
                        .unwrap_or(plugins_file),
                );
            } else if val.as_bool() == Some(true) || val.as_str().is_some_and(|s| !s.is_empty()) {
                return Some(plugins_file);
            }
        }
    }
    None
}

fn find_in(
    read: &[PathBuf],
    skills: &[BundledSkill],
    version: &str,
) -> (Option<PathBuf>, Option<String>, Vec<StaleSkillEntry>) {
    let found = read
        .iter()
        .find(|folder| {
            skills.iter().all(|s| {
                has_skill(folder, &s.name) && is_pdd_skill_copy(&folder.join(&s.name), &s.digest)
            })
        })
        .cloned();
    let stale_skills: Vec<StaleSkillEntry> = match &found {
        Some(folder) => skills
            .iter()
            .filter_map(|s| {
                found_state(&folder.join(&s.name), version, &s.digest).map(|(state, ver)| {
                    StaleSkillEntry {
                        name: s.name.clone(),
                        state,
                        version: ver,
                    }
                })
            })
            .collect(),
        None => Vec::new(),
    };
    let stale = if stale_skills.is_empty() {
        None
    } else if stale_skills.iter().all(|s| s.state == "older") {
        Some("older".to_string())
    } else {
        Some("differs".to_string())
    };
    (found, stale, stale_skills)
}

fn remove_owned_retired_skills(root: &Path, ctx: &RetiredCtx) -> Result<Vec<PathBuf>, String> {
    let mut removed = Vec::new();
    for &name in RETIRED_SKILL_NAMES {
        let dest = root.join(name);
        match retired_entry_kind(&dest, ctx)? {
            Some(RetiredKind::Symlink) => {
                remove_symlink_cross_platform(&dest)
                    .map_err(|e| format!("unlink {}: {e}", dest.display()))?;
                removed.push(dest);
            }
            Some(RetiredKind::Dir) => {
                fs::remove_dir_all(&dest).map_err(|e| format!("rmdir {}: {e}", dest.display()))?;
                removed.push(dest);
            }
            None => {}
        }
    }
    Ok(removed)
}

fn retired_skill_info(dest: &Path, ctx: &RetiredCtx) -> Option<(String, Option<String>)> {
    let kind = retired_entry_kind(dest, ctx).ok()??;
    match kind {
        RetiredKind::Symlink => {
            let ver = fs::canonicalize(dest)
                .ok()
                .and_then(|r| marker_version(&r).or_else(|| skill_frontmatter_version(&r)));
            Some(("symlink".to_string(), ver))
        }
        RetiredKind::Dir => {
            let ver = marker_version(dest).or_else(|| skill_frontmatter_version(dest));
            Some(("dir".to_string(), ver))
        }
    }
}

fn find_retired_in(folder: &Path, ctx: &RetiredCtx) -> Vec<RetiredSkillEntry> {
    RETIRED_SKILL_NAMES
        .iter()
        .filter_map(|&name| {
            retired_skill_info(&folder.join(name), ctx).map(|(kind, version)| RetiredSkillEntry {
                name: name.to_string(),
                kind,
                version,
            })
        })
        .collect()
}

fn setup_agent(
    agent: &str,
    root: PathBuf,
    read: &[PathBuf],
    plugin_managed: Option<PathBuf>,
    skills: &[BundledSkill],
    version: &str,
    ctx: &RetiredCtx,
) -> AgentSkillSetupResult {
    if let Some(plugin_path) = plugin_managed {
        let mut res = AgentSkillSetupResult {
            agent: agent.to_string(),
            root: root.clone(),
            found: Some(plugin_path),
            plugin_managed: true,
            stale: None,
            stale_skills: Vec::new(),
            newer_skills: Vec::new(),
            collisions: Vec::new(),
            installed: Vec::new(),
            updated: Vec::new(),
            removed: Vec::new(),
            error: None,
        };
        match remove_owned_retired_skills(&root, ctx) {
            Ok(rem) => res.removed = rem,
            Err(e) => res.error = Some(e),
        }
        return res;
    }

    let mut res = AgentSkillSetupResult {
        agent: agent.to_string(),
        root: root.clone(),
        found: None,
        plugin_managed: false,
        stale: None,
        stale_skills: Vec::new(),
        newer_skills: Vec::new(),
        collisions: Vec::new(),
        installed: Vec::new(),
        updated: Vec::new(),
        removed: Vec::new(),
        error: None,
    };

    let run = (|| -> Result<(), String> {
        for skill in skills {
            let dest = root.join(&skill.name);
            let bundled_fm_ver = bundled_skill_frontmatter_version(skill);
            if let Some(installed_version) = installed_newer_skill_version(&dest, version) {
                res.newer_skills.push(NewerSkillEntry {
                    name: skill.name.clone(),
                    path: dest.clone(),
                    installed_version,
                    cli_version: version.to_string(),
                });
            }
            if copy_state(&dest, version, &skill.digest, bundled_fm_ver.as_deref())?
                == CopyState::Update
            {
                res.updated.push(copy_skill(skill, &root, version)?);
            }
        }
        let (found, stale, stale_skills) = find_in(read, skills, version);
        res.found = found;
        res.stale = stale;
        res.stale_skills = stale_skills;
        if res.found.is_none() {
            for skill in skills {
                let dest = root.join(&skill.name);
                let bundled_fm_ver = bundled_skill_frontmatter_version(skill);
                if copy_state(&dest, version, &skill.digest, bundled_fm_ver.as_deref())?
                    == CopyState::Missing
                {
                    res.installed.push(copy_skill(skill, &root, version)?);
                } else if is_unmarked_skill_collision(&dest, &skill.digest) {
                    res.collisions.push(dest);
                }
            }
        }
        res.removed.extend(remove_owned_retired_skills(&root, ctx)?);
        Ok(())
    })();

    if let Err(err) = run {
        res.error = Some(err);
    }
    res
}

fn has_owned_skill(root: &Path, ctx: &RetiredCtx) -> bool {
    if !fs::metadata(root).map(|m| m.is_dir()).unwrap_or(false) {
        return false;
    }
    for &name in PDD_SKILL_NAMES {
        if pdd_managed(&root.join(name)).unwrap_or(false) {
            return true;
        }
    }
    for &name in RETIRED_SKILL_NAMES {
        if retired_entry_kind(&root.join(name), ctx)
            .ok()
            .flatten()
            .is_some()
        {
            return true;
        }
    }
    false
}

fn has_owned_retired_skill(root: &Path, ctx: &RetiredCtx) -> bool {
    if !fs::metadata(root).map(|m| m.is_dir()).unwrap_or(false) {
        return false;
    }
    RETIRED_SKILL_NAMES.iter().any(|&name| {
        retired_entry_kind(&root.join(name), ctx)
            .ok()
            .flatten()
            .is_some()
    })
}

fn custom_skills_dirs_state_file(home: &Path, env: &BTreeMap<String, String>) -> Option<PathBuf> {
    let mut env_copy = env.clone();
    if !home.as_os_str().is_empty() {
        env_copy
            .entry("HOME".to_string())
            .or_insert_with(|| home.to_string_lossy().into_owned());
    }
    let state_base = resolve_pdd_state_base(&env_copy);
    (!state_base.as_os_str().is_empty()).then(|| state_base.join(CUSTOM_SKILLS_DIRS_FILE))
}

fn read_custom_skills_dirs_file(file: &Path) -> Vec<PathBuf> {
    let Ok(raw) = fs::read_to_string(file) else {
        return Vec::new();
    };
    let Ok(parsed) = serde_json::from_str::<Value>(&raw) else {
        return Vec::new();
    };
    let Some(arr) = parsed.get("dirs").and_then(Value::as_array) else {
        return Vec::new();
    };
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for item in arr {
        let Some(s) = item.as_str().map(str::trim).filter(|s| !s.is_empty()) else {
            continue;
        };
        let path = PathBuf::from(s);
        if !path.is_absolute() {
            continue;
        }
        let key = canonical_path(&path);
        if seen.insert(key) {
            out.push(path);
        }
    }
    out
}

fn record_custom_skills_dir(
    home: &Path,
    env: &BTreeMap<String, String>,
    custom_root: &Path,
    known_roots: &[PathBuf],
) {
    let canon = canonical_path(custom_root);
    if !canon.is_absolute() || known_roots.iter().any(|root| canonical_path(root) == canon) {
        return;
    }
    let Some(state_file) = custom_skills_dirs_state_file(home, env) else {
        return;
    };
    let mut dirs = read_custom_skills_dirs_file(&state_file);
    if !dirs
        .iter()
        .any(|existing| canonical_path(existing) == canon)
    {
        dirs.push(canon);
    }
    let list: Vec<String> = dirs
        .into_iter()
        .map(|p| p.to_string_lossy().into_owned())
        .collect();
    let payload = format!("{}\n", serde_json::json!({ "dirs": list }));
    let _ = write_atomic_private(&state_file, payload.as_bytes(), 0o700, 0o600);
}

pub(crate) fn recorded_custom_skills_dirs(env: &BTreeMap<String, String>) -> Vec<PathBuf> {
    let state_base = resolve_pdd_state_base(env);
    if state_base.as_os_str().is_empty() {
        return Vec::new();
    }
    read_custom_skills_dirs_file(&state_base.join(CUSTOM_SKILLS_DIRS_FILE))
}

pub fn setup_skills(opts: &SetupSkillsOptions<'_>) -> Result<Vec<AgentSkillSetupResult>, String> {
    let bundle = load_bundled_skills(opts.package_root)?;
    let ctx = RetiredCtx {
        known_agent_roots: canonical_user_skill_roots(
            opts.home,
            opts.claude_config_dir,
            opts.codex_home,
        ),
        project_roots: None,
        home: Some(opts.home.to_path_buf()),
    };

    if let Some(custom) = opts.skills_dir.map(str::trim).filter(|s| !s.is_empty()) {
        let custom_root = if Path::new(custom).is_absolute() {
            PathBuf::from(custom)
        } else {
            opts.cwd.join(custom)
        };
        let res = setup_agent(
            "Custom",
            custom_root.clone(),
            std::slice::from_ref(&custom_root),
            None,
            &bundle.skills,
            &bundle.version,
            &ctx,
        );
        if res.error.is_none() {
            record_custom_skills_dir(opts.home, opts.env, &custom_root, &ctx.known_agent_roots);
        }
        return Ok(vec![res]);
    }

    let plugin_managed = has_claude_plugin_install(opts.home, opts.claude_config_dir);
    let claude_detected = has_claude_code_install(opts.home, opts.claude_config_dir, opts.env);
    let agy_detected = has_antigravity_install(opts.home, opts.env);
    let mut seen = HashSet::new();
    let mut results = Vec::new();

    for entry in user_skill_roots(opts.home, opts.claude_config_dir, opts.codex_home) {
        let should_target = match entry.install_policy {
            InstallPolicy::Always => true,
            InstallPolicy::IfAgentDetectedOrOwned => {
                let detected = match entry.agent {
                    SkillAgent::Antigravity => agy_detected,
                    SkillAgent::Claude => claude_detected,
                    SkillAgent::Codex => false,
                };
                detected || has_owned_skill(&entry.path, &ctx)
            }
            InstallPolicy::IfOwnedOnly => has_owned_skill(&entry.path, &ctx),
        };
        if !should_target {
            continue;
        }
        let inserted = seen.insert(canonical_path(&entry.path));
        if entry.install_policy != InstallPolicy::Always && !inserted {
            continue;
        }
        let plugin = if entry.agent == SkillAgent::Claude {
            plugin_managed.clone()
        } else {
            None
        };
        let root = entry.path;
        results.push(setup_agent(
            entry.agent.setup_label(),
            root.clone(),
            &[root],
            plugin,
            &bundle.skills,
            &bundle.version,
            &ctx,
        ));
    }

    Ok(results)
}

fn read_sync_state_version(sync_file: &Path) -> Option<String> {
    let raw = fs::read_to_string(sync_file).ok()?;
    let v = serde_json::from_str::<Value>(&raw).ok()?;
    v.get("version")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .map(String::from)
}

fn sync_state_matches_current(sync_file: &Path, version: &str) -> bool {
    let Ok(raw) = fs::read_to_string(sync_file) else {
        return false;
    };
    let Ok(v) = serde_json::from_str::<Value>(&raw) else {
        return false;
    };
    let Some(synced) = v
        .get("version")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
    else {
        return false;
    };
    match compare_versions(synced, version) {
        std::cmp::Ordering::Greater => true,
        std::cmp::Ordering::Less => false,
        std::cmp::Ordering::Equal => v
            .get("skills")
            .and_then(Value::as_array)
            .is_some_and(|arr| {
                arr.len() == PDD_SKILL_NAMES.len()
                    && arr
                        .iter()
                        .zip(PDD_SKILL_NAMES.iter())
                        .all(|(val, expected)| val.as_str() == Some(*expected))
            }),
    }
}

fn write_sync_state(sync_file: &Path, version: &str) {
    if read_sync_state_version(sync_file)
        .as_deref()
        .is_some_and(|existing| compare_versions(existing, version) == std::cmp::Ordering::Greater)
    {
        return;
    }
    let payload = format!(
        "{}\n",
        serde_json::json!({ "version": version, "skills": PDD_SKILL_NAMES })
    );
    let _ = write_atomic_private(sync_file, payload.as_bytes(), 0o700, 0o600);
}

/// Completes a pre-rename (`0.1.68` and earlier) `pdd update` skill handoff where the older
/// updater ran its in-process sync against the newly installed package, stamping retired
/// `pdd-autopilot` with `current_version` without installing `autopilot`.
/// Returns `true` only when that exact handoff fingerprint is detected and repaired; stays
/// strictly read-only for all other states (stale/older skills, unrelated retired skills, etc.).
pub fn complete_legacy_update_skill_handoff(opts: &SyncSkillsOptions<'_>) -> bool {
    if opts.home.as_os_str().is_empty() {
        return false;
    }
    let version = read_package_version(opts.package_root);
    let claude_plugin = has_claude_plugin_install(opts.home, opts.claude_config_dir).is_some();

    let needs_handoff = user_skill_roots(opts.home, opts.claude_config_dir, opts.codex_home)
        .into_iter()
        .filter(|entry| !(entry.agent == SkillAgent::Claude && claude_plugin))
        .any(|entry| {
            let root = &entry.path;
            let legacy = root.join("pdd-autopilot");
            let replacement = root.join("autopilot");
            !has_skill(root, "autopilot")
                && !replacement.exists()
                && pdd_managed(&legacy).unwrap_or(false)
                && marker_version(&legacy)
                    .as_deref()
                    .is_some_and(|v| compare_versions(v, &version) == std::cmp::Ordering::Equal)
        });
    if !needs_handoff {
        return false;
    }
    let force_opts = SyncSkillsOptions {
        package_root: opts.package_root,
        home: opts.home,
        claude_config_dir: opts.claude_config_dir,
        codex_home: opts.codex_home,
        state_root: opts.state_root,
        env: opts.env,
        force: true,
    };
    let outcome = sync_owned_user_skills(&force_opts);
    !outcome.updated.is_empty() && outcome.errors.is_empty()
}

fn collect_newer_user_skills(opts: &SyncSkillsOptions<'_>, version: &str) -> Vec<NewerSkillEntry> {
    let claude_plugin = has_claude_plugin_install(opts.home, opts.claude_config_dir).is_some();
    let mut seen = HashSet::new();
    let mut newer = Vec::new();
    for entry in user_skill_roots(opts.home, opts.claude_config_dir, opts.codex_home) {
        if entry.agent == SkillAgent::Claude && claude_plugin {
            continue;
        }
        if !seen.insert(canonical_path(&entry.path)) {
            continue;
        }
        for &name in PDD_SKILL_NAMES {
            let dest = entry.path.join(name);
            if let Some(installed_version) = installed_newer_skill_version(&dest, version) {
                newer.push(NewerSkillEntry {
                    name: name.to_string(),
                    path: dest,
                    installed_version,
                    cli_version: version.to_string(),
                });
            }
        }
    }
    newer
}

pub fn sync_owned_user_skills(opts: &SyncSkillsOptions<'_>) -> SyncSkillsOutcome {
    if opts.home.as_os_str().is_empty() {
        return SyncSkillsOutcome {
            updated: Vec::new(),
            updated_instructions: Vec::new(),
            errors: Vec::new(),
            newer_skills: Vec::new(),
            warnings: Vec::new(),
        };
    }
    let home_str = opts.home.to_string_lossy().into_owned();
    let home_opt = (!home_str.is_empty()).then_some(home_str.as_str());
    let version = read_package_version(opts.package_root);
    let resolved_state_root = match opts.state_root {
        Some(sr) => sr.to_path_buf(),
        None => {
            let mut env_copy = opts.env.clone();
            env_copy
                .entry("HOME".to_string())
                .or_insert_with(|| opts.home.to_string_lossy().into_owned());
            resolve_pdd_state_base(&env_copy)
        }
    };
    let sync_file = resolved_state_root.join("skills-sync.json");
    if !opts.force && sync_state_matches_current(&sync_file, &version) {
        let newer_skills = collect_newer_user_skills(opts, &version);
        let warnings = format_cli_skill_skew_warnings(&newer_skills, home_opt);
        return SyncSkillsOutcome {
            updated: Vec::new(),
            updated_instructions: Vec::new(),
            errors: Vec::new(),
            newer_skills,
            warnings,
        };
    }

    let ctx = RetiredCtx {
        known_agent_roots: canonical_user_skill_roots(
            opts.home,
            opts.claude_config_dir,
            opts.codex_home,
        ),
        project_roots: None,
        home: Some(opts.home.to_path_buf()),
    };
    let claude_plugin = has_claude_plugin_install(opts.home, opts.claude_config_dir).is_some();

    let mut seen = HashSet::new();
    let mut inspected_roots = Vec::new();
    let mut owned_roots = Vec::new();
    let mut retired_only_roots = Vec::new();
    for entry in user_skill_roots(opts.home, opts.claude_config_dir, opts.codex_home) {
        let key = canonical_path(&entry.path);
        if !seen.insert(key) {
            continue;
        }
        inspected_roots.push(entry.path.clone());
        if entry.agent == SkillAgent::Claude && claude_plugin {
            if has_owned_retired_skill(&entry.path, &ctx) {
                retired_only_roots.push(entry.path);
            }
        } else if has_owned_skill(&entry.path, &ctx) {
            owned_roots.push(entry.path);
        }
    }

    if owned_roots.is_empty() && retired_only_roots.is_empty() {
        let mut warnings = Vec::new();
        let updated_instructions = sync_refresh_global_blocks(opts, home_opt, &mut warnings);
        let any_retired = inspected_roots
            .iter()
            .any(|r| !find_retired_in(r, &ctx).is_empty());
        if !any_retired {
            write_sync_state(&sync_file, &version);
        }
        return SyncSkillsOutcome {
            updated: Vec::new(),
            updated_instructions,
            errors: Vec::new(),
            newer_skills: Vec::new(),
            warnings,
        };
    }

    let mut updated = Vec::new();
    let mut errors = Vec::new();
    let mut newer_skills = Vec::new();
    let skills = if !owned_roots.is_empty() {
        match load_bundled_skills(opts.package_root) {
            Ok(b) => b.skills,
            Err(err) => {
                errors.push((
                    opts.package_root
                        .map(Path::to_path_buf)
                        .unwrap_or_else(|| opts.home.to_path_buf()),
                    err,
                ));
                return SyncSkillsOutcome {
                    updated,
                    updated_instructions: Vec::new(),
                    errors,
                    newer_skills,
                    warnings: Vec::new(),
                };
            }
        }
    } else {
        Vec::new()
    };

    for root in owned_roots {
        let mut changed = false;
        let step = (|| -> Result<(), String> {
            for skill in &skills {
                let dest = root.join(&skill.name);
                let bundled_fm_ver = bundled_skill_frontmatter_version(skill);
                if let Some(installed_version) = installed_newer_skill_version(&dest, &version) {
                    newer_skills.push(NewerSkillEntry {
                        name: skill.name.clone(),
                        path: dest.clone(),
                        installed_version,
                        cli_version: version.clone(),
                    });
                }
                let state = copy_state(&dest, &version, &skill.digest, bundled_fm_ver.as_deref())?;
                if state == CopyState::Update || state == CopyState::Missing {
                    copy_skill(skill, &root, &version)?;
                    changed = true;
                }
            }
            if !remove_owned_retired_skills(&root, &ctx)?.is_empty() {
                changed = true;
            }
            Ok(())
        })();
        match step {
            Ok(()) => {
                if changed {
                    updated.push(root);
                }
            }
            Err(err) => errors.push((root, err)),
        }
    }

    for root in retired_only_roots {
        match remove_owned_retired_skills(&root, &ctx) {
            Ok(rem) if !rem.is_empty() => updated.push(root),
            Ok(_) => {}
            Err(err) => errors.push((root, err)),
        }
    }

    let any_retired = inspected_roots
        .iter()
        .any(|r| !find_retired_in(r, &ctx).is_empty());
    if errors.is_empty() && !any_retired {
        write_sync_state(&sync_file, &version);
    }

    let mut warnings = format_cli_skill_skew_warnings(&newer_skills, home_opt);
    let updated_instructions = if newer_skills.is_empty() {
        sync_refresh_global_blocks(opts, home_opt, &mut warnings)
    } else {
        Vec::new()
    };
    SyncSkillsOutcome {
        updated,
        updated_instructions,
        errors,
        newer_skills,
        warnings,
    }
}

pub fn find_skills(
    package_root: Option<&Path>,
    cwd: &Path,
    home: &Path,
    claude_config_dir: Option<&Path>,
    codex_home: Option<&Path>,
) -> Result<Vec<SkillDiscoveryRow>, String> {
    let bundle = load_bundled_skills(package_root)?;
    let all_user_roots = user_skill_roots(home, claude_config_dir, codex_home);
    let user_roots = canonical_user_skill_roots(home, claude_config_dir, codex_home);
    let user_root_set: HashSet<PathBuf> = user_roots.iter().cloned().collect();
    let all_project_roots = project_skill_roots(cwd, home, &user_root_set);
    let project_roots: HashSet<PathBuf> = all_project_roots
        .iter()
        .map(|r| canonical_path(&r.path))
        .collect();

    let ctx_for = |scope: Option<&str>| -> RetiredCtx {
        if scope == Some("project") {
            let mut known = user_roots.clone();
            known.extend(project_roots.iter().cloned());
            RetiredCtx {
                known_agent_roots: known,
                project_roots: Some(project_roots.iter().cloned().collect()),
                home: Some(home.to_path_buf()),
            }
        } else {
            RetiredCtx {
                known_agent_roots: user_roots.clone(),
                project_roots: None,
                home: Some(home.to_path_buf()),
            }
        }
    };

    let scope_of = |folder: Option<&Path>| -> Option<String> {
        let f = folder?;
        let key = canonical_path(f);
        if user_root_set.contains(&key) {
            Some("user".to_string())
        } else if project_roots.contains(&key) {
            Some("project".to_string())
        } else {
            Some("user".to_string())
        }
    };

    let mut results = Vec::new();
    for agent in [
        SkillAgent::Codex,
        SkillAgent::Claude,
        SkillAgent::Antigravity,
    ] {
        let mut read: Vec<PathBuf> = all_project_roots
            .iter()
            .filter(|r| r.agent == agent && r.primary_read)
            .map(|r| r.path.clone())
            .collect();
        read.extend(
            all_user_roots
                .iter()
                .filter(|r| r.agent == agent && r.primary_read)
                .map(|r| r.path.clone()),
        );
        let (found, stale, stale_skills) = find_in(&read, &bundle.skills, &bundle.version);
        let scope = scope_of(found.as_deref());
        let retired_skills = found
            .as_deref()
            .map(|f| find_retired_in(f, &ctx_for(scope.as_deref())))
            .unwrap_or_default();
        results.push(SkillDiscoveryRow {
            agent: agent.setup_label().to_string(),
            scope,
            root: found.clone(),
            found,
            stale,
            stale_skills,
            retired_skills,
        });
    }

    let mut seen: HashSet<PathBuf> = results
        .iter()
        .filter_map(|r| r.found.as_deref())
        .map(canonical_path)
        .collect();

    let mut extra_candidates: Vec<(PathBuf, &str, &str)> = Vec::new();
    for entry in &all_project_roots {
        extra_candidates.push((entry.path.clone(), entry.agent.setup_label(), "project"));
    }
    for entry in &all_user_roots {
        extra_candidates.push((entry.path.clone(), entry.agent.setup_label(), "user"));
    }

    for (folder, agent, scope) in extra_candidates {
        let key = canonical_path(&folder);
        if !seen.insert(key.clone()) {
            continue;
        }
        let eff_scope = if user_root_set.contains(&key) {
            "user"
        } else {
            scope
        };
        let stale_skills: Vec<StaleSkillEntry> = bundle
            .skills
            .iter()
            .filter_map(|s| {
                let dest = folder.join(&s.name);
                if !has_skill(&folder, &s.name) || !is_pdd_skill_copy(&dest, &s.digest) {
                    return None;
                }
                found_state(&dest, &bundle.version, &s.digest).map(|(state, ver)| StaleSkillEntry {
                    name: s.name.clone(),
                    state,
                    version: ver,
                })
            })
            .collect();
        let retired_skills = find_retired_in(&folder, &ctx_for(Some(eff_scope)));
        let has_older = stale_skills.iter().any(|s| s.state == "older");
        if has_older || !retired_skills.is_empty() {
            let has_any = bundle.skills.iter().any(|s| {
                has_skill(&folder, &s.name) && is_pdd_skill_copy(&folder.join(&s.name), &s.digest)
            });
            let stale = if stale_skills.is_empty() {
                None
            } else if stale_skills.iter().all(|s| s.state == "older") {
                Some("older".to_string())
            } else {
                Some("differs".to_string())
            };
            results.push(SkillDiscoveryRow {
                agent: agent.to_string(),
                scope: Some(eff_scope.to_string()),
                root: Some(folder.clone()),
                found: has_any.then_some(folder),
                stale,
                stale_skills,
                retired_skills,
            });
        }
    }

    Ok(results)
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
    use std::cmp::Ordering;

    fn make_pkg(root: &Path, version: &str, body_tag: &str) -> PathBuf {
        let pkg = root.join(format!("pkg-{version}-{body_tag}"));
        fs::create_dir_all(pkg.join("skills/pdd")).unwrap();
        fs::create_dir_all(pkg.join("skills/autopilot")).unwrap();
        fs::write(
            pkg.join("package.json"),
            format!("{{\"name\":\"@promptdriven/pdd\",\"version\":\"{version}\"}}\n"),
        )
        .unwrap();
        for name in PDD_SKILL_NAMES {
            fs::write(
                pkg.join("skills").join(name).join("SKILL.md"),
                format!(
                    "---\nname: {name}\nmetadata:\n  pdd-skills: {version}\n---\n{name} {version} {body_tag}\n"
                ),
            )
            .unwrap();
        }
        pkg
    }

    #[test]
    fn compare_versions_handles_semver_and_prereleases() {
        assert_eq!(compare_versions("0.1.65", "0.1.66"), Ordering::Less);
        assert_eq!(compare_versions("0.1.66", "0.1.65"), Ordering::Greater);
        assert_eq!(compare_versions("0.1.66", "0.1.66"), Ordering::Equal);
        assert_eq!(compare_versions("0.1.66-rc.1", "0.1.66"), Ordering::Less);
        assert_eq!(compare_versions("0.1.66", "0.1.66-rc.1"), Ordering::Greater);
        assert_eq!(
            compare_versions("0.1.66-rc.2", "0.1.66-rc.10"),
            Ordering::Less
        );
        assert_eq!(
            compare_versions("0.1.66-alpha.1", "0.1.66-beta.1"),
            Ordering::Less
        );
        assert_eq!(
            compare_versions("0.1.66+build.1", "0.1.66+build.2"),
            Ordering::Equal
        );
    }

    #[test]
    fn sync_owned_user_skills_refuses_downgrade_and_allows_upgrade_and_missing() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let home = root.join("home");
        let state = root.join("state");
        let claude_skills = home.join(".claude/skills");
        fs::create_dir_all(&claude_skills).unwrap();
        fs::write(home.join(".claude.json"), "{}\n").unwrap();

        let pkg_65 = make_pkg(root, "0.1.65", "old");
        let pkg_66 = make_pkg(root, "0.1.66", "new");
        let pkg_66_rc = make_pkg(root, "0.1.66-rc.1", "rc");
        let pkg_66_alt = make_pkg(root, "0.1.66", "refresh");
        let env = BTreeMap::new();

        // Install 0.1.66 initially via setup_skills into ~/.claude/skills.
        let setup_res = setup_skills(&SetupSkillsOptions {
            package_root: Some(&pkg_66),
            cwd: root,
            home: &home,
            claude_config_dir: None,
            codex_home: None,
            skills_dir: None,
            env: &env,
        })
        .unwrap();
        assert!(setup_res.iter().all(|r| r.error.is_none()));
        assert!(fs::read_to_string(claude_skills.join("pdd/SKILL.md"))
            .unwrap()
            .contains("0.1.66 new"));

        // Seed skills-sync.json at 0.1.66.
        write_sync_state(&state.join("skills-sync.json"), "0.1.66");

        // 1. Running older 0.1.65 binary (force=false AND force=true) MUST NOT downgrade 0.1.66.
        for force in [false, true] {
            let outcome = sync_owned_user_skills(&SyncSkillsOptions {
                package_root: Some(&pkg_65),
                home: &home,
                claude_config_dir: None,
                codex_home: None,
                state_root: Some(&state),
                env: &env,
                force,
            });
            assert!(outcome.errors.is_empty());
            assert!(
                outcome.updated.is_empty(),
                "older 0.1.65 must not overwrite 0.1.66 (force={force}): {:?}",
                outcome.updated
            );
            assert!(fs::read_to_string(claude_skills.join("pdd/SKILL.md"))
                .unwrap()
                .contains("0.1.66 new"));
            assert_eq!(
                read_sync_state_version(&state.join("skills-sync.json")).as_deref(),
                Some("0.1.66"),
                "skills-sync.json must not downgrade to 0.1.65"
            );
        }

        // 2. Running prerelease 0.1.66-rc.1 MUST NOT downgrade stable 0.1.66.
        let rc_out = sync_owned_user_skills(&SyncSkillsOptions {
            package_root: Some(&pkg_66_rc),
            home: &home,
            claude_config_dir: None,
            codex_home: None,
            state_root: Some(&state),
            env: &env,
            force: true,
        });
        assert!(rc_out.updated.is_empty());
        assert!(fs::read_to_string(claude_skills.join("pdd/SKILL.md"))
            .unwrap()
            .contains("0.1.66 new"));

        // 3. Corrupt marker alongside 0.1.66 SKILL.md MUST NOT downgrade when 0.1.65 runs.
        fs::write(claude_skills.join("pdd/.pdd-skill.json"), "{broken json").unwrap();
        let corrupt_out = sync_owned_user_skills(&SyncSkillsOptions {
            package_root: Some(&pkg_65),
            home: &home,
            claude_config_dir: None,
            codex_home: None,
            state_root: Some(&state),
            env: &env,
            force: true,
        });
        assert!(corrupt_out.updated.is_empty());
        assert!(fs::read_to_string(claude_skills.join("pdd/SKILL.md"))
            .unwrap()
            .contains("0.1.66 new"));

        // 4. Same-version differing copy (0.1.66 refresh) DOES update.
        let same_out = sync_owned_user_skills(&SyncSkillsOptions {
            package_root: Some(&pkg_66_alt),
            home: &home,
            claude_config_dir: None,
            codex_home: None,
            state_root: Some(&state),
            env: &env,
            force: true,
        });
        assert!(same_out.updated.contains(&claude_skills));
        assert!(fs::read_to_string(claude_skills.join("pdd/SKILL.md"))
            .unwrap()
            .contains("0.1.66 refresh"));

        // 5. Missing bundled skill still installs cleanly.
        fs::remove_dir_all(claude_skills.join("autopilot")).unwrap();
        let missing_out = sync_owned_user_skills(&SyncSkillsOptions {
            package_root: Some(&pkg_66_alt),
            home: &home,
            claude_config_dir: None,
            codex_home: None,
            state_root: Some(&state),
            env: &env,
            force: true,
        });
        assert!(missing_out.updated.contains(&claude_skills));
        assert!(claude_skills.join("autopilot/SKILL.md").is_file());

        // 6. Upgrade 0.1.65 -> 0.1.66 succeeds cleanly.
        let home2 = root.join("home2");
        let state2 = root.join("state2");
        fs::create_dir_all(&home2).unwrap();
        fs::write(home2.join(".claude.json"), "{}\n").unwrap();
        setup_skills(&SetupSkillsOptions {
            package_root: Some(&pkg_65),
            cwd: root,
            home: &home2,
            claude_config_dir: None,
            codex_home: None,
            skills_dir: None,
            env: &env,
        })
        .unwrap();
        write_sync_state(&state2.join("skills-sync.json"), "0.1.65");
        let up_out = sync_owned_user_skills(&SyncSkillsOptions {
            package_root: Some(&pkg_66),
            home: &home2,
            claude_config_dir: None,
            codex_home: None,
            state_root: Some(&state2),
            env: &env,
            force: false,
        });
        assert!(up_out.errors.is_empty());
        assert!(up_out.updated.contains(&home2.join(".claude/skills")));
        assert!(
            fs::read_to_string(home2.join(".claude/skills/pdd/SKILL.md"))
                .unwrap()
                .contains("0.1.66 new")
        );
        assert_eq!(
            read_sync_state_version(&state2.join("skills-sync.json")).as_deref(),
            Some("0.1.66")
        );
    }

    #[test]
    fn executable_on_path_uses_split_paths_and_windows_pathext_matching() {
        let tmp = tempfile::tempdir().unwrap();
        let dir_a = tmp.path().join("bin a");
        let dir_b = tmp.path().join("bin b");
        fs::create_dir_all(&dir_a).unwrap();
        fs::create_dir_all(&dir_b).unwrap();

        // Cross-platform PATH splitting with std::env::join_paths (handles spaces and OS separator).
        let tool_path = dir_b.join("mytool");
        fs::write(&tool_path, "#!/bin/sh\nexit 0\n").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&tool_path, fs::Permissions::from_mode(0o755)).unwrap();
            // Non-executable file in earlier PATH dir must be skipped on Unix.
            let non_exec = dir_a.join("mytool");
            fs::write(&non_exec, "not executable\n").unwrap();
            fs::set_permissions(&non_exec, fs::Permissions::from_mode(0o644)).unwrap();
        }
        let joined = std::env::join_paths([&dir_a, &dir_b]).unwrap();
        let mut env = BTreeMap::new();
        env.insert("PATH".to_string(), joined.to_string_lossy().into_owned());
        #[cfg(not(windows))]
        {
            assert_eq!(find_executable_on_path("mytool", &env), Some(tool_path));
            assert!(executable_on_path("mytool", &env));
            assert!(!executable_on_path("absent-tool", &env));
        }

        // Windows PATHEXT extension matching (tested directly on every platform).
        let win_dir = tmp.path().join("win-bin");
        fs::create_dir_all(&win_dir).unwrap();
        fs::write(win_dir.join("git.exe"), "MZ").unwrap();
        fs::write(win_dir.join("codex.CMD"), "@echo off\r\n").unwrap();
        fs::write(win_dir.join("claude.bat"), "@echo off\r\n").unwrap();
        fs::write(win_dir.join("bare-only"), "no ext").unwrap();

        assert_eq!(
            find_executable_in_dir(&win_dir, "git", None, true),
            Some(win_dir.join("git.exe"))
        );
        assert_eq!(
            find_executable_in_dir(&win_dir, "git.exe", None, true),
            Some(win_dir.join("git.exe"))
        );
        assert_eq!(
            find_executable_in_dir(&win_dir, "codex", Some(".EXE;.CMD;.BAT"), true),
            Some(win_dir.join("codex.CMD"))
        );
        assert_eq!(
            find_executable_in_dir(&win_dir, "claude", Some(".EXE;.CMD;.BAT"), true),
            Some(win_dir.join("claude.bat"))
        );
        assert_eq!(
            find_executable_in_dir(&win_dir, "bare-only", Some(".EXE;.CMD;.BAT"), true),
            None,
            "extensionless file must not match under Windows PATHEXT rules"
        );
    }
}
