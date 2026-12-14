// Prompt: prompts/cli/skills-install.prompt.md

//! Single source of truth for PDD user and project agent skill roots.
//!
//! Every consumer across setup, auto-sync, discovery, retired-skill cleanup,
//! `pdd doctor`, and CLI help-doc lookup derives its agent skill directories from
//! this module so agent paths cannot drift across call sites.

use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

/// Supported coding agents with managed user skill roots.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SkillAgent {
    Codex,
    Claude,
    Antigravity,
}

impl SkillAgent {
    /// Canonical agent name used by `setup_skills` and `find_skills`.
    pub const fn setup_label(self) -> &'static str {
        match self {
            Self::Codex => "Codex",
            Self::Claude => "Claude",
            Self::Antigravity => "Antigravity",
        }
    }
}

/// Installation policy for a user skill root during `setup_skills`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InstallPolicy {
    /// Primary laptop-wide root always targeted by `pdd setup`.
    Always,
    /// Targeted by `pdd setup` when the agent is detected on the machine, or
    /// individually when the folder already holds PDD-owned or retired skills.
    IfAgentDetectedOrOwned,
    /// Secondary/legacy root never created when absent; refreshed only when it
    /// already holds PDD-owned or removable retired skills.
    IfOwnedOnly,
}

/// Complete descriptor for a single user-level agent skill root.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UserSkillRoot {
    pub agent: SkillAgent,
    pub path: PathBuf,
    pub doctor_label: &'static str,
    pub install_policy: InstallPolicy,
    /// Whether `find_skills` checks this root during primary per-agent lookup.
    pub primary_read: bool,
    /// Whether `pdd doctor` treats this as a primary root (reported even when absent).
    pub doctor_primary: bool,
    /// Whether `pdd doctor` flags missing skills in this root when its agent is detected.
    pub doctor_required_when_detected: bool,
}

/// Complete descriptor for a project-local skill root (read-only discovery only).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProjectSkillRoot {
    pub agent: SkillAgent,
    pub path: PathBuf,
    pub primary_read: bool,
}

/// Relative project-local skill directories inspected read-only by `find_skills`
/// and classified by warning formatters. PDD never writes into project folders.
const PROJECT_SKILL_SPECS: &[(&str, SkillAgent, bool)] = &[
    (".agents/skills", SkillAgent::Codex, true),
    (".codex/skills", SkillAgent::Codex, false),
    (".claude/skills", SkillAgent::Claude, true),
];

/// Relative user-level Antigravity/Gemini skill roots under `$HOME`.
///
/// `~/.gemini/skills` is loaded by Antigravity CLI (`agy`) on macOS/newer builds;
/// `~/.gemini/config/skills` is Antigravity's global discovery path on Linux/IDE.
const ANTIGRAVITY_SKILL_REL_PATHS: &[(&str, bool)] =
    &[(".gemini/skills", true), (".gemini/config/skills", false)];

pub(crate) fn canonical_path(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

/// Parse an environment variable as an absolute path, trimming whitespace and
/// ignoring empty or relative values.
pub fn parse_abs_env_path(env: &BTreeMap<String, String>, key: &str) -> Option<PathBuf> {
    env.get(key)
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .filter(|p| p.is_absolute())
}

/// Resolve the Claude Code base directory (`$CLAUDE_CONFIG_DIR` when absolute,
/// otherwise `<home>/.claude`). Returns `None` only when neither an absolute
/// override nor a non-empty `home` is available.
pub fn resolve_claude_base(home: &Path, claude_config_dir: Option<&Path>) -> Option<PathBuf> {
    match claude_config_dir {
        Some(dir) if dir.is_absolute() => Some(dir.to_path_buf()),
        _ if !home.as_os_str().is_empty() => Some(home.join(".claude")),
        _ => None,
    }
}

/// Default primary user skill root (`<home>/.agents/skills`).
pub fn default_primary_skill_root(home: &Path) -> Option<PathBuf> {
    (!home.as_os_str().is_empty()).then(|| home.join(".agents/skills"))
}

/// Detect whether Claude Code is installed on this machine.
///
/// Shared by skill setup, MCP setup, and `pdd doctor` so detection rules stay
/// identical everywhere. Never treats a bare `~/.claude/` or `~/.claude/skills/`
/// directory as Claude Code.
pub fn has_claude_code_install(
    home: &Path,
    claude_config_dir: Option<&Path>,
    env: &BTreeMap<String, String>,
) -> bool {
    if crate::skills::executable_on_path("claude", env) {
        return true;
    }
    if let Some(dir) = claude_config_dir {
        if !dir.as_os_str().is_empty() {
            return true;
        }
    }
    if home.as_os_str().is_empty() {
        return false;
    }
    if home.join(".claude.json").exists() {
        return true;
    }
    let claude_base = home.join(".claude");
    claude_base.join("settings.json").exists() || claude_base.join("plugins").exists()
}

/// Detect whether Antigravity (`agy`) is installed on this machine.
///
/// Shared by skill setup, MCP setup, and `pdd doctor` so detection rules stay
/// identical everywhere. Never treats a bare `~/.gemini` or `~/.gemini/config`
/// directory as Antigravity.
pub fn has_antigravity_install(home: &Path, env: &BTreeMap<String, String>) -> bool {
    if home.as_os_str().is_empty() {
        return false;
    }
    home.join(".gemini/antigravity-cli").exists()
        || home.join(".gemini/config/mcp_config.json").exists()
        || crate::skills::executable_on_path("agy", env)
}

/// Authoritative ordered list of all user-level agent skill roots.
///
/// Consumed by `setup_skills`, `sync_owned_user_skills`, `find_skills`,
/// retired-skill cleanup (`RetiredCtx::known_agent_roots`), `pdd doctor`, and
/// CLI help-doc resolution.
pub fn user_skill_roots(
    home: &Path,
    claude_config_dir: Option<&Path>,
    codex_home: Option<&Path>,
) -> Vec<UserSkillRoot> {
    let mut roots = Vec::new();
    let has_home = !home.as_os_str().is_empty();

    if has_home {
        roots.push(UserSkillRoot {
            agent: SkillAgent::Codex,
            path: home.join(".agents/skills"),
            doctor_label: "Codex / Gemini",
            install_policy: InstallPolicy::Always,
            primary_read: true,
            doctor_primary: true,
            doctor_required_when_detected: true,
        });
    }

    if let Some(claude_base) = resolve_claude_base(home, claude_config_dir) {
        roots.push(UserSkillRoot {
            agent: SkillAgent::Claude,
            path: claude_base.join("skills"),
            doctor_label: "Claude Code",
            install_policy: InstallPolicy::IfAgentDetectedOrOwned,
            primary_read: true,
            doctor_primary: true,
            doctor_required_when_detected: true,
        });
    }

    if has_home {
        for &(rel, required_when_detected) in ANTIGRAVITY_SKILL_REL_PATHS {
            roots.push(UserSkillRoot {
                agent: SkillAgent::Antigravity,
                path: home.join(rel),
                doctor_label: "Antigravity",
                install_policy: InstallPolicy::IfAgentDetectedOrOwned,
                primary_read: true,
                doctor_primary: false,
                doctor_required_when_detected: required_when_detected,
            });
        }
        roots.push(UserSkillRoot {
            agent: SkillAgent::Codex,
            path: home.join(".codex/skills"),
            doctor_label: "Codex (legacy)",
            install_policy: InstallPolicy::IfOwnedOnly,
            primary_read: false,
            doctor_primary: false,
            doctor_required_when_detected: false,
        });
    }

    if let Some(ch) = codex_home.filter(|p| p.is_absolute()) {
        roots.push(UserSkillRoot {
            agent: SkillAgent::Codex,
            path: ch.join("skills"),
            doctor_label: "Codex (CODEX_HOME)",
            install_policy: InstallPolicy::IfOwnedOnly,
            primary_read: false,
            doctor_primary: false,
            doctor_required_when_detected: false,
        });
    }

    roots
}

/// Canonicalized, deduplicated user skill root paths for membership checks and
/// retired-skill symlink cleanup.
pub fn canonical_user_skill_roots(
    home: &Path,
    claude_config_dir: Option<&Path>,
    codex_home: Option<&Path>,
) -> Vec<PathBuf> {
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for entry in user_skill_roots(home, claude_config_dir, codex_home) {
        let canon = canonical_path(&entry.path);
        if seen.insert(canon.clone()) {
            out.push(canon);
        }
    }
    out
}

/// Ordered, canonical-deduplicated user skill root paths (preserving display paths).
///
/// Useful for read-only lookups outside `pdd-setup` such as `pdd help` doc discovery.
pub fn user_skill_root_paths(
    home: &Path,
    claude_config_dir: Option<&Path>,
    codex_home: Option<&Path>,
) -> Vec<PathBuf> {
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for entry in user_skill_roots(home, claude_config_dir, codex_home) {
        if seen.insert(canonical_path(&entry.path)) {
            out.push(entry.path);
        }
    }
    out
}

/// Project-local skill roots under `cwd` (empty when `cwd` is `$HOME`),
/// excluding any folder that canonicalizes to a user-level skill root.
pub(crate) fn project_skill_roots(
    cwd: &Path,
    home: &Path,
    user_root_set: &HashSet<PathBuf>,
) -> Vec<ProjectSkillRoot> {
    if !home.as_os_str().is_empty() && canonical_path(cwd) == canonical_path(home) {
        return Vec::new();
    }
    PROJECT_SKILL_SPECS
        .iter()
        .filter_map(|&(rel, agent, primary_read)| {
            let path = cwd.join(rel);
            (!user_root_set.contains(&canonical_path(&path))).then_some(ProjectSkillRoot {
                agent,
                path,
                primary_read,
            })
        })
        .collect()
}

/// Return true if `folder` matches one of the project-local skill directories
/// under `cwd` (and `cwd` is distinct from `home`).
pub(crate) fn is_project_skill_folder(folder: &Path, cwd: &Path, home: &Path) -> bool {
    if !home.as_os_str().is_empty() && canonical_path(cwd) == canonical_path(home) {
        return false;
    }
    PROJECT_SKILL_SPECS
        .iter()
        .any(|&(rel, _, _)| cwd.join(rel) == folder)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn user_skill_roots_contains_all_agents_in_canonical_order() {
        let home = Path::new("/tmp/fake-home");
        let custom_codex = Path::new("/tmp/custom-codex");
        let roots = user_skill_roots(home, None, Some(custom_codex));
        let paths: Vec<PathBuf> = roots.iter().map(|r| r.path.clone()).collect();
        assert_eq!(
            paths,
            vec![
                home.join(".agents/skills"),
                home.join(".claude/skills"),
                home.join(".gemini/skills"),
                home.join(".gemini/config/skills"),
                home.join(".codex/skills"),
                custom_codex.join("skills"),
            ]
        );
        assert_eq!(roots[0].install_policy, InstallPolicy::Always);
        assert_eq!(
            roots[1].install_policy,
            InstallPolicy::IfAgentDetectedOrOwned
        );
        assert_eq!(
            roots[2].install_policy,
            InstallPolicy::IfAgentDetectedOrOwned
        );
        assert_eq!(
            roots[3].install_policy,
            InstallPolicy::IfAgentDetectedOrOwned
        );
        assert!(roots[2].doctor_required_when_detected);
        assert!(!roots[3].doctor_required_when_detected);
        assert_eq!(roots[4].install_policy, InstallPolicy::IfOwnedOnly);
        assert_eq!(roots[5].install_policy, InstallPolicy::IfOwnedOnly);
    }

    #[test]
    fn user_skill_roots_respects_claude_config_dir_and_ignores_relative_overrides() {
        let home = Path::new("/tmp/fake-home");
        let abs_claude = Path::new("/tmp/custom-claude");
        let rel = Path::new("relative/path");

        let roots = user_skill_roots(home, Some(abs_claude), Some(rel));
        let paths: Vec<PathBuf> = roots.iter().map(|r| r.path.clone()).collect();
        assert_eq!(
            paths,
            vec![
                home.join(".agents/skills"),
                abs_claude.join("skills"),
                home.join(".gemini/skills"),
                home.join(".gemini/config/skills"),
                home.join(".codex/skills"),
            ]
        );
    }

    #[test]
    fn user_skill_roots_handles_empty_home_with_absolute_overrides() {
        let abs_claude = Path::new("/tmp/custom-claude");
        let abs_codex = Path::new("/tmp/custom-codex");
        let roots = user_skill_roots(Path::new(""), Some(abs_claude), Some(abs_codex));
        let paths: Vec<PathBuf> = roots.iter().map(|r| r.path.clone()).collect();
        assert_eq!(
            paths,
            vec![abs_claude.join("skills"), abs_codex.join("skills")]
        );
    }
}
