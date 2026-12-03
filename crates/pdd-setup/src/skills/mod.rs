pub(crate) mod bundled;

pub use bundled::{BUNDLED_VERSION, PDD_SKILL_NAMES, RETIRED_SKILL_NAMES};

use bundled::{
    digest_dir, load_bundled_skills, read_package_version, write_skill_payload, BundledSkill,
};
use pdd_infra::fs_safe::{resolve_pdd_state_base, write_atomic_private};
use regex::Regex;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const MARKER: &str = ".pdd-skill.json";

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

#[derive(Debug, Clone)]
pub struct AgentSkillSetupResult {
    pub agent: String,
    pub root: PathBuf,
    pub found: Option<PathBuf>,
    pub plugin_managed: bool,
    pub stale: Option<String>,
    pub stale_skills: Vec<StaleSkillEntry>,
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
    pub errors: Vec<(PathBuf, String)>,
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

fn version_parts(version: &str) -> [u64; 3] {
    let mut parts = [0u64; 3];
    for (idx, seg) in version.split('.').take(3).enumerate() {
        let digits: String = seg.chars().take_while(|c| c.is_ascii_digit()).collect();
        parts[idx] = digits.parse().unwrap_or(0);
    }
    parts
}

pub(crate) fn compare_versions(a: &str, b: &str) -> std::cmp::Ordering {
    version_parts(a).cmp(&version_parts(b))
}

fn canonical_path(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

fn has_git_dir(dir: &Path) -> bool {
    dir.join(".git").exists()
}

fn is_inside_git_checkout(target_path: &Path, home: Option<&Path>) -> bool {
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

fn is_inside_any_root(target_path: &Path, roots: &[PathBuf]) -> bool {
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

pub(crate) fn skill_frontmatter_version(dir: &Path) -> Option<String> {
    static FM_RE: OnceLock<Regex> = OnceLock::new();
    static VER_RE: OnceLock<Regex> = OnceLock::new();
    let skill_file = dir.join("SKILL.md");
    let meta = fs::symlink_metadata(&skill_file).ok()?;
    if !meta.file_type().is_file() {
        return None;
    }
    let text = fs::read_to_string(&skill_file).ok()?;
    let fm_re =
        FM_RE.get_or_init(|| Regex::new(r"(?s)^---\r?\n(.*?)\r?\n---(?:\r?\n|$)").expect("regex"));
    let fm = fm_re.captures(&text)?.get(1)?.as_str();
    let ver_re = VER_RE.get_or_init(|| {
        Regex::new(r#"(?m)^\s*pdd-skills:\s*["']?(\d[\d.]*(?:-[0-9A-Za-z.-]+)?)"#).expect("regex")
    });
    ver_re.captures(fm).map(|c| c[1].to_string())
}

fn has_marker_file(dir: &Path) -> Result<bool, String> {
    match fs::symlink_metadata(dir.join(MARKER)) {
        Ok(m) => Ok(m.file_type().is_file()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(format!("lstat {}: {e}", dir.join(MARKER).display())),
    }
}

fn marker_version(dir: &Path) -> Option<String> {
    let marker = dir.join(MARKER);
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

fn pdd_managed(dest: &Path) -> Result<bool, String> {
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

fn copy_state(dest: &Path, version: &str, sum: &str) -> Result<CopyState, String> {
    let info = match fs::symlink_metadata(dest) {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(CopyState::Missing),
        Err(e) => return Err(format!("lstat {}: {e}", dest.display())),
    };
    if !info.file_type().is_dir() || has_git_dir(dest) {
        return Ok(CopyState::Keep);
    }
    if has_marker_file(dest)? {
        let Ok(raw) = fs::read_to_string(dest.join(MARKER)) else {
            return Ok(CopyState::Update);
        };
        let Ok(marker) = serde_json::from_str::<Value>(&raw) else {
            return Ok(CopyState::Update);
        };
        let mver = marker.get("version").and_then(Value::as_str).unwrap_or("");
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
        fs::write(staging.join(MARKER), format!("{marker_json}\n"))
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
    match fs::read_to_string(dir.join(MARKER)) {
        Ok(text) => {
            let Ok(marker) = serde_json::from_str::<Value>(&text) else {
                return Some(("differs".to_string(), None));
            };
            let mver = marker.get("version").and_then(Value::as_str);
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

fn has_skill(folder: &Path, name: &str) -> bool {
    fs::metadata(folder.join(name).join("SKILL.md"))
        .map(|m| m.is_file())
        .unwrap_or(false)
}

pub(crate) fn resolve_claude_base(home: &Path, claude_config_dir: Option<&Path>) -> PathBuf {
    match claude_config_dir {
        Some(dir) if dir.is_absolute() => dir.to_path_buf(),
        _ => home.join(".claude"),
    }
}

fn user_agent_skill_roots(
    home: &Path,
    claude_config_dir: Option<&Path>,
    codex_home: Option<&Path>,
) -> Vec<PathBuf> {
    let mut roots = Vec::new();
    if !home.as_os_str().is_empty() {
        roots.push(home.join(".agents/skills"));
        roots.push(home.join(".codex/skills"));
        roots.push(home.join(".gemini/config/skills"));
        roots.push(home.join(".gemini/skills"));
    }
    if let Some(ch) = codex_home.filter(|p| p.is_absolute()) {
        roots.push(ch.join("skills"));
    }
    if !home.as_os_str().is_empty() || claude_config_dir.is_some_and(Path::is_absolute) {
        roots.push(resolve_claude_base(home, claude_config_dir).join("skills"));
    }
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for r in roots {
        let c = canonical_path(&r);
        if seen.insert(c.clone()) {
            out.push(c);
        }
    }
    out
}

pub(crate) fn executable_on_path(name: &str, env: &BTreeMap<String, String>) -> bool {
    let Some(path_val) = env.get("PATH") else {
        return false;
    };
    for folder in path_val.split(':').filter(|s| !s.is_empty()) {
        let full = Path::new(folder).join(name);
        if let Ok(meta) = fs::metadata(&full) {
            if is_executable_metadata(&meta) {
                return true;
            }
        }
    }
    false
}

fn has_antigravity_install(home: &Path, env: &BTreeMap<String, String>) -> bool {
    if home.as_os_str().is_empty() {
        return false;
    }
    home.join(".gemini/antigravity-cli").exists()
        || home.join(".gemini/config/mcp_config.json").exists()
        || executable_on_path("agy", env)
}

pub fn has_claude_plugin_install(home: &Path, claude_config_dir: Option<&Path>) -> Option<PathBuf> {
    static KEY_RE: OnceLock<Regex> = OnceLock::new();
    if home.as_os_str().is_empty() && !claude_config_dir.is_some_and(Path::is_absolute) {
        return None;
    }
    let plugins_file = resolve_claude_base(home, claude_config_dir)
        .join("plugins")
        .join("installed_plugins.json");
    let raw = fs::read_to_string(&plugins_file).ok()?;
    let parsed: Value = serde_json::from_str(&raw).ok()?;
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
        .find(|folder| skills.iter().all(|s| has_skill(folder, &s.name)))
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
                fs::remove_file(&dest).map_err(|e| format!("unlink {}: {e}", dest.display()))?;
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
        installed: Vec::new(),
        updated: Vec::new(),
        removed: Vec::new(),
        error: None,
    };

    let run = (|| -> Result<(), String> {
        for skill in skills {
            if copy_state(&root.join(&skill.name), version, &skill.digest)? == CopyState::Update {
                res.updated.push(copy_skill(skill, &root, version)?);
            }
        }
        let (found, stale, stale_skills) = find_in(read, skills, version);
        res.found = found;
        res.stale = stale;
        res.stale_skills = stale_skills;
        if res.found.is_none() {
            for skill in skills {
                if copy_state(&root.join(&skill.name), version, &skill.digest)?
                    == CopyState::Missing
                {
                    res.installed.push(copy_skill(skill, &root, version)?);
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

fn secondary_codex_roots(home: &Path, codex_home: Option<&Path>) -> Vec<PathBuf> {
    if home.as_os_str().is_empty() {
        return Vec::new();
    }
    let mut roots = vec![home.join(".codex/skills")];
    if let Some(ch) = codex_home.filter(|p| p.is_absolute()) {
        roots.push(ch.join("skills"));
    }
    roots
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

pub fn setup_skills(opts: &SetupSkillsOptions<'_>) -> Result<Vec<AgentSkillSetupResult>, String> {
    let bundle = load_bundled_skills(opts.package_root)?;
    let ctx = RetiredCtx {
        known_agent_roots: user_agent_skill_roots(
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
        return Ok(vec![setup_agent(
            "Custom",
            custom_root.clone(),
            &[custom_root],
            None,
            &bundle.skills,
            &bundle.version,
            &ctx,
        )]);
    }

    let codex_root = opts.home.join(".agents/skills");
    let claude_root = resolve_claude_base(opts.home, opts.claude_config_dir).join("skills");
    let plugin_managed = has_claude_plugin_install(opts.home, opts.claude_config_dir);
    let agy_root = opts.home.join(".gemini/config/skills");

    let mut results = vec![
        setup_agent(
            "Codex",
            codex_root.clone(),
            &[codex_root],
            None,
            &bundle.skills,
            &bundle.version,
            &ctx,
        ),
        setup_agent(
            "Claude",
            claude_root.clone(),
            &[claude_root],
            plugin_managed,
            &bundle.skills,
            &bundle.version,
            &ctx,
        ),
    ];

    if has_antigravity_install(opts.home, opts.env) || has_owned_skill(&agy_root, &ctx) {
        results.push(setup_agent(
            "Antigravity",
            agy_root.clone(),
            &[agy_root],
            None,
            &bundle.skills,
            &bundle.version,
            &ctx,
        ));
    }

    let mut seen: HashSet<PathBuf> = results.iter().map(|r| canonical_path(&r.root)).collect();
    for root in secondary_codex_roots(opts.home, opts.codex_home) {
        let key = canonical_path(&root);
        if !seen.insert(key) {
            continue;
        }
        if has_owned_skill(&root, &ctx) {
            results.push(setup_agent(
                "Codex",
                root.clone(),
                &[root],
                None,
                &bundle.skills,
                &bundle.version,
                &ctx,
            ));
        }
    }

    Ok(results)
}

fn write_sync_state(sync_file: &Path, version: &str) {
    let payload = format!("{}\n", serde_json::json!({ "version": version }));
    let _ = write_atomic_private(sync_file, payload.as_bytes(), 0o700, 0o600);
}

pub fn sync_owned_user_skills(opts: &SyncSkillsOptions<'_>) -> SyncSkillsOutcome {
    if opts.home.as_os_str().is_empty() {
        return SyncSkillsOutcome {
            updated: Vec::new(),
            errors: Vec::new(),
        };
    }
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
    if !opts.force {
        if let Ok(raw) = fs::read_to_string(&sync_file) {
            if let Ok(v) = serde_json::from_str::<Value>(&raw) {
                if v.get("version").and_then(Value::as_str) == Some(version.as_str()) {
                    return SyncSkillsOutcome {
                        updated: Vec::new(),
                        errors: Vec::new(),
                    };
                }
            }
        }
    }

    let ctx = RetiredCtx {
        known_agent_roots: user_agent_skill_roots(
            opts.home,
            opts.claude_config_dir,
            opts.codex_home,
        ),
        project_roots: None,
        home: Some(opts.home.to_path_buf()),
    };
    let claude_root = resolve_claude_base(opts.home, opts.claude_config_dir).join("skills");
    let claude_plugin = has_claude_plugin_install(opts.home, opts.claude_config_dir).is_some();

    let mut candidates = vec![opts.home.join(".agents/skills")];
    candidates.extend(secondary_codex_roots(opts.home, opts.codex_home));
    if !claude_plugin {
        candidates.push(claude_root.clone());
    }
    candidates.push(opts.home.join(".gemini/config/skills"));

    let mut seen = HashSet::new();
    let mut inspected_roots = Vec::new();
    let mut owned_roots = Vec::new();
    for root in candidates {
        let key = canonical_path(&root);
        if !seen.insert(key) {
            continue;
        }
        inspected_roots.push(root.clone());
        if has_owned_skill(&root, &ctx) {
            owned_roots.push(root);
        }
    }
    let mut retired_only_roots = Vec::new();
    if claude_plugin {
        let key = canonical_path(&claude_root);
        if seen.insert(key) {
            inspected_roots.push(claude_root.clone());
            if has_owned_retired_skill(&claude_root, &ctx) {
                retired_only_roots.push(claude_root);
            }
        }
    }

    if owned_roots.is_empty() && retired_only_roots.is_empty() {
        let any_retired = inspected_roots
            .iter()
            .any(|r| !find_retired_in(r, &ctx).is_empty());
        if !any_retired {
            write_sync_state(&sync_file, &version);
        }
        return SyncSkillsOutcome {
            updated: Vec::new(),
            errors: Vec::new(),
        };
    }

    let mut updated = Vec::new();
    let mut errors = Vec::new();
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
                return SyncSkillsOutcome { updated, errors };
            }
        }
    } else {
        Vec::new()
    };

    for root in owned_roots {
        let mut changed = false;
        let step = (|| -> Result<(), String> {
            for skill in &skills {
                let state = copy_state(&root.join(&skill.name), &version, &skill.digest)?;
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

    SyncSkillsOutcome { updated, errors }
}

pub fn find_skills(
    package_root: Option<&Path>,
    cwd: &Path,
    home: &Path,
    claude_config_dir: Option<&Path>,
    codex_home: Option<&Path>,
) -> Result<Vec<SkillDiscoveryRow>, String> {
    let bundle = load_bundled_skills(package_root)?;
    let claude_root = resolve_claude_base(home, claude_config_dir).join("skills");
    let user_roots = user_agent_skill_roots(home, claude_config_dir, codex_home);
    let user_root_set: HashSet<PathBuf> = user_roots.iter().cloned().collect();
    let same_as_home = !home.as_os_str().is_empty() && canonical_path(cwd) == canonical_path(home);
    let raw_project_list: Vec<PathBuf> = if same_as_home {
        Vec::new()
    } else {
        [".agents/skills", ".codex/skills", ".claude/skills"]
            .into_iter()
            .map(|rel| cwd.join(rel))
            .filter(|folder| !user_root_set.contains(&canonical_path(folder)))
            .collect()
    };
    let project_roots: HashSet<PathBuf> =
        raw_project_list.iter().map(|p| canonical_path(p)).collect();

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

    let mut codex_read = Vec::new();
    if !same_as_home {
        codex_read.push(cwd.join(".agents/skills"));
    }
    codex_read.push(home.join(".agents/skills"));

    let mut claude_read = Vec::new();
    if !same_as_home {
        claude_read.push(cwd.join(".claude/skills"));
    }
    claude_read.push(claude_root.clone());

    let agy_read = vec![home.join(".gemini/config/skills")];

    let mut results = Vec::new();
    for (agent, read) in [
        ("Codex", codex_read),
        ("Claude", claude_read),
        ("Antigravity", agy_read),
    ] {
        let (found, stale, stale_skills) = find_in(&read, &bundle.skills, &bundle.version);
        let scope = scope_of(found.as_deref());
        let retired_skills = found
            .as_deref()
            .map(|f| find_retired_in(f, &ctx_for(scope.as_deref())))
            .unwrap_or_default();
        results.push(SkillDiscoveryRow {
            agent: agent.to_string(),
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
    if !same_as_home {
        extra_candidates.push((cwd.join(".agents/skills"), "Codex", "project"));
        extra_candidates.push((cwd.join(".codex/skills"), "Codex", "project"));
    }
    extra_candidates.push((home.join(".agents/skills"), "Codex", "user"));
    if let Some(ch) = codex_home.filter(|p| p.is_absolute()) {
        extra_candidates.push((ch.join("skills"), "Codex", "user"));
    }
    extra_candidates.push((home.join(".codex/skills"), "Codex", "user"));
    if !same_as_home {
        extra_candidates.push((cwd.join(".claude/skills"), "Claude", "project"));
    }
    extra_candidates.push((claude_root, "Claude", "user"));
    extra_candidates.push((home.join(".gemini/config/skills"), "Antigravity", "user"));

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
                if !has_skill(&folder, &s.name) {
                    return None;
                }
                found_state(&folder.join(&s.name), &bundle.version, &s.digest).map(
                    |(state, ver)| StaleSkillEntry {
                        name: s.name.clone(),
                        state,
                        version: ver,
                    },
                )
            })
            .collect();
        let retired_skills = find_retired_in(&folder, &ctx_for(Some(eff_scope)));
        let has_older = stale_skills.iter().any(|s| s.state == "older");
        if has_older || !retired_skills.is_empty() {
            let has_any = bundle.skills.iter().any(|s| has_skill(&folder, &s.name));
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
