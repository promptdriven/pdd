use crate::install::kind::norm_path;
use crate::install::path_diag::{
    clean_diag_text, resolve_canonical_pdd_target, safe_quote_shell_path, shorten_home_path,
    HostInstallDiagnosis,
};
use crate::skills::bundled::{digest_dir, load_bundled_skills};
use crate::skills::{executable_on_path, PDD_SKILL_NAMES, RETIRED_SKILL_NAMES};
use pdd_infra::fs_safe::read_bounded_utf8;
use pdd_infra::toml_util::parse_toml_to_json;
use regex::Regex;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const MAX_CONFIG_BYTES: u64 = 2 * 1024 * 1024;
const SKILL_MARKER: &str = ".pdd-skill.json";
const INSTRUCTION_MAX_BYTES: usize = 256 * 1024;
const INSTRUCTION_FILES: &[&str] = &["AGENTS.md", "CLAUDE.md"];
const INSTRUCTION_START: &str = "<!-- pdd:start -->";
const INSTRUCTION_END: &str = "<!-- pdd:end -->";
const INSTRUCTION_REMEDIATION: &str = "pdd init";

pub(super) fn parse_semver(version: &str) -> Option<[u64; 3]> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"^v?(\d+)\.(\d+)\.(\d+)").expect("valid regex"));
    let caps = re.captures(version.trim())?;
    Some([
        caps[1].parse().ok()?,
        caps[2].parse().ok()?,
        caps[3].parse().ok()?,
    ])
}

pub(super) fn compare_semver(a: &str, b: &str) -> Option<std::cmp::Ordering> {
    Some(parse_semver(a)?.cmp(&parse_semver(b)?))
}

fn safe_realpath(target: &Path) -> PathBuf {
    fs::canonicalize(target).unwrap_or_else(|_| target.to_path_buf())
}

fn read_json_bounded(file: &Path) -> Option<Value> {
    let st = fs::metadata(file).ok()?;
    if !st.is_file() || st.len() > MAX_CONFIG_BYTES {
        return None;
    }
    let text = fs::read_to_string(file).ok()?;
    let val: Value = serde_json::from_str(&text).ok()?;
    (val.is_object() || val.is_array()).then_some(val)
}

fn read_skill_frontmatter_version(dir: &Path) -> Option<String> {
    static FM_RE: OnceLock<Regex> = OnceLock::new();
    static VER_RE: OnceLock<Regex> = OnceLock::new();
    let text = fs::read_to_string(dir.join("SKILL.md")).ok()?;
    let fm_re =
        FM_RE.get_or_init(|| Regex::new(r"(?s)^---\r?\n(.*?)\r?\n---").expect("valid regex"));
    let ver_re = VER_RE.get_or_init(|| {
        Regex::new(r#"(?m)^\s*pdd-skills:\s*["']?(\d[\d.]*)"#).expect("valid regex")
    });
    let fm = fm_re.captures(&text)?.get(1)?.as_str();
    Some(ver_re.captures(fm)?.get(1)?.as_str().to_string())
}

fn detect_claude_plugin_read_only(home: &str, claude_config_dir: Option<&Path>) -> Option<String> {
    static KEY_RE: OnceLock<Regex> = OnceLock::new();
    let key_re = KEY_RE
        .get_or_init(|| Regex::new(r"(?i)^(?:pdd(?:@|$)|promptdriven/pdd(?:@|$))").expect("valid"));

    let claude_base = match claude_config_dir {
        Some(dir) if dir.is_absolute() => dir.to_path_buf(),
        _ if !home.is_empty() => Path::new(home).join(".claude"),
        _ => return None,
    };
    let plugins_file = claude_base.join("plugins/installed_plugins.json");
    let parsed = read_json_bounded(&plugins_file)?;
    let fallback = plugins_file.to_string_lossy().into_owned();
    let entries = parsed
        .as_object()
        .and_then(|o| o.get("plugins"))
        .filter(|v| v.is_object() || v.is_array())
        .unwrap_or(&parsed);

    if let Some(arr) = entries.as_array() {
        for item in arr {
            let id = ["name", "id", "plugin", "repository"]
                .into_iter()
                .find_map(|k| item.get(k).and_then(|v| v.as_str()))
                .unwrap_or("");
            if key_re.is_match(id) {
                return Some(
                    item.get("installPath")
                        .and_then(|v| v.as_str())
                        .map(str::to_string)
                        .unwrap_or(fallback),
                );
            }
        }
        return None;
    }

    if let Some(obj) = entries.as_object() {
        for (key, value) in obj {
            if !key_re.is_match(key) {
                continue;
            }
            if let Some(arr) = value.as_array() {
                if !arr.is_empty() {
                    return Some(
                        arr[0]
                            .get("installPath")
                            .and_then(|v| v.as_str())
                            .map(str::to_string)
                            .unwrap_or(fallback),
                    );
                }
            } else if let Some(m) = value.as_object() {
                return Some(
                    m.get("installPath")
                        .and_then(|v| v.as_str())
                        .map(str::to_string)
                        .unwrap_or(fallback),
                );
            } else if !value.is_null() && value.as_bool() != Some(false) {
                return Some(fallback);
            }
        }
    }
    None
}

fn has_skill_file(root: &Path, name: &str) -> bool {
    root.join(name).join("SKILL.md").is_file()
}

struct RetiredEntry {
    name: String,
    marked: bool,
}

fn inspect_retired_skill(root: &Path, name: &str) -> Option<RetiredEntry> {
    let dir = root.join(name);
    let st = fs::symlink_metadata(&dir).ok()?;
    if !st.file_type().is_dir() {
        return None;
    }
    let has_marker = fs::symlink_metadata(dir.join(SKILL_MARKER))
        .map(|m| m.file_type().is_file())
        .unwrap_or(false);
    if has_marker {
        return Some(RetiredEntry {
            name: name.to_string(),
            marked: true,
        });
    }
    if has_skill_file(root, name) {
        return Some(RetiredEntry {
            name: name.to_string(),
            marked: false,
        });
    }
    None
}

struct SkillInspectResult {
    state: String,
    version: Option<String>,
    marked: bool,
}

fn inspect_skill_entry(
    dir: &Path,
    bundled_version: &str,
    bundled_digest: Option<&str>,
) -> SkillInspectResult {
    if let Ok(marker_text) = fs::read_to_string(dir.join(SKILL_MARKER)) {
        let Ok(Value::Object(marker)) = serde_json::from_str::<Value>(&marker_text) else {
            return SkillInspectResult {
                state: "differs".to_string(),
                version: None,
                marked: true,
            };
        };
        let marker_version = marker
            .get("version")
            .and_then(|v| v.as_str())
            .map(str::to_string);
        let marker_digest = marker.get("digest").and_then(|v| v.as_str());
        let cmp = marker_version
            .as_deref()
            .and_then(|v| compare_semver(v, bundled_version));
        return match cmp {
            Some(std::cmp::Ordering::Less) => SkillInspectResult {
                state: "older".to_string(),
                version: marker_version,
                marked: true,
            },
            Some(std::cmp::Ordering::Equal) if marker_digest != bundled_digest => {
                SkillInspectResult {
                    state: "differs".to_string(),
                    version: marker_version,
                    marked: true,
                }
            }
            None => SkillInspectResult {
                state: "differs".to_string(),
                version: marker_version,
                marked: true,
            },
            _ => SkillInspectResult {
                state: "current".to_string(),
                version: marker_version,
                marked: true,
            },
        };
    }

    if let Some(bd) = bundled_digest {
        if let Ok(d) = digest_dir(dir) {
            if d == bd {
                return SkillInspectResult {
                    state: "current".to_string(),
                    version: Some(bundled_version.to_string()),
                    marked: false,
                };
            }
        }
    }
    let fm_ver = read_skill_frontmatter_version(dir);
    let cmp = fm_ver
        .as_deref()
        .and_then(|v| compare_semver(v, bundled_version));
    match cmp {
        Some(std::cmp::Ordering::Less) => SkillInspectResult {
            state: "older".to_string(),
            version: fm_ver,
            marked: false,
        },
        Some(std::cmp::Ordering::Greater) => SkillInspectResult {
            state: "current".to_string(),
            version: fm_ver,
            marked: false,
        },
        _ => SkillInspectResult {
            state: "differs".to_string(),
            version: fm_ver,
            marked: false,
        },
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorFinding {
    pub check: String,
    pub severity: String,
    pub code: String,
    pub message: String,
    pub path: Option<String>,
    pub remediation: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorStaleSkill {
    pub name: String,
    pub state: String,
    pub version: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorSkillRoot {
    pub agent: String,
    pub root: String,
    pub status: String,
    pub version: Option<String>,
    pub stale: Option<String>,
    pub stale_skills: Vec<DoctorStaleSkill>,
    pub retired_skills: Vec<String>,
    pub remediation: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorSkillsCheck {
    pub status: String,
    pub claude_plugin: Option<String>,
    pub roots: Vec<DoctorSkillRoot>,
    pub remediations: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorMcpAgent {
    pub name: String,
    pub file: String,
    pub status: String,
    pub configured_bin: Option<String>,
    pub detail: Option<String>,
    pub remediation: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorMcpCheck {
    pub status: String,
    pub agents: Vec<DoctorMcpAgent>,
    pub remediations: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorInstructionFile {
    pub file: String,
    pub status: String,
    pub stale: Vec<String>,
    pub remediation: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorInstructionsCheck {
    pub status: String,
    pub files: Vec<DoctorInstructionFile>,
    pub remediations: Vec<String>,
}

pub(super) fn check_skills_health(
    package_root: Option<&Path>,
    env: &BTreeMap<String, String>,
    home: &str,
    pdd_version: &str,
) -> (DoctorSkillsCheck, Vec<DoctorFinding>) {
    let claude_config_dir = env
        .get("CLAUDE_CONFIG_DIR")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty() && Path::new(s).is_absolute())
        .map(PathBuf::from);
    let codex_home = env
        .get("CODEX_HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty() && Path::new(s).is_absolute())
        .map(PathBuf::from);

    if home.is_empty() && claude_config_dir.is_none() && codex_home.is_none() {
        return (
            DoctorSkillsCheck {
                status: "ok".to_string(),
                claude_plugin: None,
                roots: Vec::new(),
                remediations: Vec::new(),
            },
            Vec::new(),
        );
    }

    let bundled_skills: Vec<(String, Option<String>)> = match load_bundled_skills(package_root) {
        Ok(b) => b
            .skills
            .into_iter()
            .map(|s| (s.name, Some(s.digest)))
            .collect(),
        Err(_) => PDD_SKILL_NAMES
            .iter()
            .map(|n| ((*n).to_string(), None))
            .collect(),
    };

    let home_path = (!home.is_empty()).then(|| Path::new(home));
    let claude_base = claude_config_dir
        .clone()
        .or_else(|| home_path.map(|h| h.join(".claude")));
    let claude_plugin = detect_claude_plugin_read_only(home, claude_config_dir.as_deref());

    let agy_detected = home_path.is_some_and(|h| {
        h.join(".gemini/antigravity-cli").exists()
            || h.join(".gemini/config/mcp_config.json").exists()
            || executable_on_path("agy", env)
    });
    let gemini_detected = home_path.is_some_and(|h| h.join(".gemini/settings.json").exists())
        || executable_on_path("gemini", env);
    let claude_detected = claude_base.as_ref().is_some_and(|b| b.exists())
        || claude_config_dir
            .as_ref()
            .is_some_and(|d| d.join(".claude.json").exists())
        || home_path.is_some_and(|h| h.join(".claude.json").exists())
        || executable_on_path("claude", env);
    let codex_base = codex_home
        .clone()
        .or_else(|| home_path.map(|h| h.join(".codex")));
    let codex_detected =
        codex_base.as_ref().is_some_and(|b| b.exists()) || executable_on_path("codex", env);

    struct Candidate {
        agent: &'static str,
        root: PathBuf,
        primary: bool,
        required: bool,
        plugin_managed: Option<String>,
    }

    let mut candidates = Vec::new();
    if let Some(h) = home_path {
        candidates.push(Candidate {
            agent: "Codex / Gemini",
            root: h.join(".agents/skills"),
            primary: true,
            required: codex_detected || gemini_detected,
            plugin_managed: None,
        });
    }
    if let Some(ref cb) = claude_base {
        candidates.push(Candidate {
            agent: "Claude Code",
            root: cb.join("skills"),
            primary: true,
            required: claude_detected && claude_plugin.is_none(),
            plugin_managed: claude_plugin.clone(),
        });
    }
    if let Some(h) = home_path {
        candidates.push(Candidate {
            agent: "Antigravity",
            root: h.join(".gemini/config/skills"),
            primary: false,
            required: agy_detected,
            plugin_managed: None,
        });
        candidates.push(Candidate {
            agent: "Codex (legacy)",
            root: h.join(".codex/skills"),
            primary: false,
            required: false,
            plugin_managed: None,
        });
    }
    if let Some(ref ch) = codex_home {
        candidates.push(Candidate {
            agent: "Codex (CODEX_HOME)",
            root: ch.join("skills"),
            primary: false,
            required: false,
            plugin_managed: None,
        });
    }

    let mut seen_canon = HashSet::new();
    let mut roots = Vec::new();
    let mut findings = Vec::new();
    let mut remediations = Vec::new();
    let mut rem_seen = HashSet::new();
    let mut add_rem = |r: &str| {
        if rem_seen.insert(r.to_string()) {
            remediations.push(r.to_string());
        }
    };
    let mut any_current = claude_plugin.is_some();

    let push_retired = |root_path: &Path,
                        retired_entries: &[RetiredEntry],
                        findings: &mut Vec<DoctorFinding>,
                        add_rem: &mut dyn FnMut(&str)|
     -> Option<String> {
        let marked: Vec<&str> = retired_entries
            .iter()
            .filter(|r| r.marked)
            .map(|r| r.name.as_str())
            .collect();
        let unmarked: Vec<&str> = retired_entries
            .iter()
            .filter(|r| !r.marked)
            .map(|r| r.name.as_str())
            .collect();
        let root_str = root_path.to_string_lossy().into_owned();
        let short_root = clean_diag_text(&shorten_home_path(&root_str, Some(home)));
        if !marked.is_empty() {
            add_rem("pdd setup");
            findings.push(DoctorFinding {
                check: "skills".to_string(),
                severity: "warn".to_string(),
                code: "skills-retired".to_string(),
                message: format!("{short_root} has retired PDD skills: {}", marked.join(", ")),
                path: Some(root_str.clone()),
                remediation: Some("pdd setup".to_string()),
            });
        }
        if !unmarked.is_empty() {
            let rm_targets = unmarked
                .iter()
                .map(|name| safe_quote_shell_path(&root_path.join(name).to_string_lossy()))
                .collect::<Vec<_>>()
                .join(" ");
            let fix = format!("rm -rf {rm_targets}");
            add_rem(&fix);
            findings.push(DoctorFinding {
                check: "skills".to_string(),
                severity: "warn".to_string(),
                code: "skills-retired".to_string(),
                message: format!(
                    "{short_root} has unmarked retired PDD skills: {}",
                    unmarked.join(", ")
                ),
                path: Some(root_str),
                remediation: Some(fix.clone()),
            });
            return Some(fix);
        }
        if !marked.is_empty() {
            return Some("pdd setup".to_string());
        }
        None
    };

    for item in candidates {
        let canon = norm_path(&safe_realpath(&item.root).to_string_lossy());
        if !seen_canon.insert(canon) {
            continue;
        }
        let retired_entries: Vec<RetiredEntry> = RETIRED_SKILL_NAMES
            .iter()
            .filter_map(|name| inspect_retired_skill(&item.root, name))
            .collect();
        let retired_names: Vec<String> = retired_entries.iter().map(|r| r.name.clone()).collect();
        let root_str = item.root.to_string_lossy().into_owned();

        if item.plugin_managed.is_some() {
            let rem = if !retired_entries.is_empty() {
                push_retired(&item.root, &retired_entries, &mut findings, &mut add_rem)
            } else {
                None
            };
            roots.push(DoctorSkillRoot {
                agent: item.agent.to_string(),
                root: root_str,
                status: if !retired_entries.is_empty() {
                    "retired".to_string()
                } else {
                    "plugin-managed".to_string()
                },
                version: Some(pdd_version.to_string()),
                stale: None,
                stale_skills: Vec::new(),
                retired_skills: retired_names,
                remediation: rem,
            });
            continue;
        }

        let present_count = bundled_skills
            .iter()
            .filter(|(name, _)| has_skill_file(&item.root, name))
            .count();
        let root_exists = item.root.exists();

        if present_count == 0 {
            if !retired_entries.is_empty() {
                let rem = push_retired(&item.root, &retired_entries, &mut findings, &mut add_rem);
                roots.push(DoctorSkillRoot {
                    agent: item.agent.to_string(),
                    root: root_str,
                    status: "retired".to_string(),
                    version: None,
                    stale: None,
                    stale_skills: Vec::new(),
                    retired_skills: retired_names,
                    remediation: rem,
                });
            } else if item.required {
                add_rem("pdd setup");
                roots.push(DoctorSkillRoot {
                    agent: item.agent.to_string(),
                    root: root_str.clone(),
                    status: "missing".to_string(),
                    version: None,
                    stale: None,
                    stale_skills: Vec::new(),
                    retired_skills: Vec::new(),
                    remediation: Some("pdd setup".to_string()),
                });
                findings.push(DoctorFinding {
                    check: "skills".to_string(),
                    severity: "warn".to_string(),
                    code: "skills-missing".to_string(),
                    message: format!(
                        "{} PDD skill missing in {}",
                        item.agent,
                        clean_diag_text(&shorten_home_path(&root_str, Some(home)))
                    ),
                    path: Some(root_str),
                    remediation: Some("pdd setup".to_string()),
                });
            } else if item.primary || root_exists {
                roots.push(DoctorSkillRoot {
                    agent: item.agent.to_string(),
                    root: root_str,
                    status: "absent".to_string(),
                    version: None,
                    stale: None,
                    stale_skills: Vec::new(),
                    retired_skills: Vec::new(),
                    remediation: None,
                });
            }
            continue;
        }

        let mut stale_details: Vec<(String, String, Option<String>, bool)> = Vec::new();
        let mut observed_version = pdd_version.to_string();
        for (name, digest) in &bundled_skills {
            if !has_skill_file(&item.root, name) {
                stale_details.push((name.clone(), "missing".to_string(), None, true));
                continue;
            }
            let res = inspect_skill_entry(&item.root.join(name), pdd_version, digest.as_deref());
            if let Some(ref v) = res.version {
                observed_version = v.clone();
            }
            if res.state != "current" {
                stale_details.push((name.clone(), res.state, res.version, res.marked));
            }
        }

        if stale_details.is_empty() && retired_entries.is_empty() {
            any_current = true;
            roots.push(DoctorSkillRoot {
                agent: item.agent.to_string(),
                root: root_str,
                status: "current".to_string(),
                version: Some(observed_version),
                stale: None,
                stale_skills: Vec::new(),
                retired_skills: Vec::new(),
                remediation: None,
            });
        } else {
            let stale_kind = if stale_details.is_empty() {
                None
            } else if stale_details.iter().all(|(_, s, _, _)| s == "older") {
                Some("older".to_string())
            } else {
                Some("differs".to_string())
            };
            let stale_rem = if !stale_details.is_empty() {
                let r = if stale_details.iter().all(|(_, _, _, m)| !*m) {
                    "npx skills add promptdriven/pdd -g"
                } else {
                    "pdd setup"
                };
                add_rem(r);
                let desc = stale_details
                    .iter()
                    .map(|(n, s, v, _)| match v {
                        Some(ver) => format!("{n} {s} ({})", clean_diag_text(ver)),
                        None => format!("{n} {s}"),
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                findings.push(DoctorFinding {
                    check: "skills".to_string(),
                    severity: "warn".to_string(),
                    code: "skills-stale".to_string(),
                    message: format!(
                        "{}: {desc}",
                        clean_diag_text(&shorten_home_path(&root_str, Some(home)))
                    ),
                    path: Some(root_str.clone()),
                    remediation: Some(r.to_string()),
                });
                Some(r.to_string())
            } else {
                None
            };
            let retired_rem = if !retired_entries.is_empty() {
                push_retired(&item.root, &retired_entries, &mut findings, &mut add_rem)
            } else {
                None
            };
            let status = if !stale_details.is_empty() {
                "stale".to_string()
            } else {
                "retired".to_string()
            };
            roots.push(DoctorSkillRoot {
                agent: item.agent.to_string(),
                root: root_str,
                status,
                version: Some(observed_version),
                stale: stale_kind,
                stale_skills: stale_details
                    .into_iter()
                    .map(|(name, state, version, _)| DoctorStaleSkill {
                        name,
                        state,
                        version,
                    })
                    .collect(),
                retired_skills: retired_names,
                remediation: stale_rem.or(retired_rem),
            });
        }
    }

    if !any_current && findings.is_empty() {
        if let Some(h) = home_path {
            let default_root = h.join(".agents/skills");
            let root_str = default_root.to_string_lossy().into_owned();
            add_rem("pdd setup");
            findings.push(DoctorFinding {
                check: "skills".to_string(),
                severity: "warn".to_string(),
                code: "skills-missing".to_string(),
                message: format!(
                    "No installed PDD skill found (expected in {})",
                    clean_diag_text(&shorten_home_path(&root_str, Some(home)))
                ),
                path: Some(root_str),
                remediation: Some("pdd setup".to_string()),
            });
        }
    }

    let status = if findings.is_empty() { "ok" } else { "warn" }.to_string();
    (
        DoctorSkillsCheck {
            status,
            claude_plugin,
            roots,
            remediations,
        },
        findings,
    )
}

/// The lines strictly between one balanced `<!-- pdd:start -->` /
/// `<!-- pdd:end -->` pair. Duplicate, reversed, or unbalanced markers have no
/// well-defined span, so they yield `None` and are left to `pdd init`, which
/// already refuses them with a repair message.
fn managed_block_lines(text: &str) -> Option<Vec<&str>> {
    // Same per-line normalization as `pdd init` (`project::plan_instruction_content`):
    // a trailing CR is part of the line ending only when the line ends in LF.
    let lines: Vec<&str> = text
        .split_inclusive('\n')
        .map(|raw| match raw.strip_suffix('\n') {
            Some(line) => line.strip_suffix('\r').unwrap_or(line),
            None => raw,
        })
        .collect();
    let mut starts = Vec::new();
    let mut ends = Vec::new();
    for (idx, line) in lines.iter().enumerate() {
        if *line == INSTRUCTION_START {
            starts.push(idx);
        }
        if *line == INSTRUCTION_END {
            ends.push(idx);
        }
    }
    if starts.len() == 1 && ends.len() == 1 && starts[0] < ends[0] {
        Some(lines[starts[0] + 1..ends[0]].to_vec())
    } else {
        None
    }
}

/// Whole-token containment: `pdd-setup` matches `pdd-setup` but not
/// `pdd-setup-extra`, and `RUNBOOK.md` matches `RUNBOOK.md` but not
/// `RUNBOOK.mdx`. Separators are anything outside `[A-Za-z0-9_-]`.
fn mentions_token(text: &str, token: &str) -> bool {
    let haystack = text.to_ascii_lowercase();
    let needle = token.to_ascii_lowercase();
    let bytes = haystack.as_bytes();
    let is_sep = |b: u8| !(b.is_ascii_alphanumeric() || b == b'-' || b == b'_');
    let mut from = 0;
    while let Some(pos) = haystack[from..].find(&needle) {
        let at = from + pos;
        let before_ok = at == 0 || is_sep(bytes[at - 1]);
        let end = at + needle.len();
        let after_ok = end >= bytes.len() || is_sep(bytes[end]);
        if before_ok && after_ok {
            return true;
        }
        from = at + 1;
    }
    false
}

fn stale_instruction_refs(block: &str) -> Vec<String> {
    let mut stale = Vec::new();
    for name in RETIRED_SKILL_NAMES {
        if mentions_token(block, name) {
            stale.push((*name).to_string());
        }
    }
    if mentions_token(block, "RUNBOOK.md") {
        stale.push("RUNBOOK.md".to_string());
    }
    stale
}

/// Repository root without spawning `git`: walk up from `start` to the first
/// directory holding a `.git` entry (a directory in a normal clone, a file in a
/// worktree or submodule). Falls back to `start` outside a repository, so
/// doctor stays bounded and never runs an un-timed child process.
fn repository_root(start: &Path) -> PathBuf {
    let absolute = if start.is_absolute() {
        start.to_path_buf()
    } else {
        std::env::current_dir()
            .map(|cwd| cwd.join(start))
            .unwrap_or_else(|_| start.to_path_buf())
    };
    for dir in absolute.ancestors() {
        if fs::symlink_metadata(dir.join(".git")).is_ok() {
            return dir.to_path_buf();
        }
    }
    absolute
}

pub(super) fn check_instruction_blocks(
    cwd: &Path,
) -> (DoctorInstructionsCheck, Vec<DoctorFinding>) {
    let root = repository_root(cwd);
    let real_root = fs::canonicalize(&root).unwrap_or_else(|_| root.clone());
    let mut seen = HashSet::new();
    let mut files = Vec::new();
    let mut findings = Vec::new();
    let mut remediations = Vec::new();

    for name in INSTRUCTION_FILES {
        let path = root.join(name);
        let Ok(meta) = fs::symlink_metadata(&path) else {
            continue;
        };
        // Mirror `pdd init`: a symlink is usable only when it resolves to a
        // regular file strictly inside the repository. Anything else (broken,
        // non-regular, or pointing outside the repo) is skipped read-only.
        let target = if meta.file_type().is_symlink() {
            let Ok(resolved) = fs::canonicalize(&path) else {
                continue;
            };
            let Ok(target_meta) = fs::metadata(&resolved) else {
                continue;
            };
            let in_repo = resolved
                .strip_prefix(&real_root)
                .map(|rel| !rel.as_os_str().is_empty())
                .unwrap_or(false);
            if !target_meta.is_file() || !in_repo {
                continue;
            }
            resolved
        } else if meta.is_file() {
            path.clone()
        } else {
            continue;
        };
        let canonical = fs::canonicalize(&target).unwrap_or_else(|_| target.clone());
        if !seen.insert(canonical) {
            continue;
        }
        // Bound the read itself, not only a prior metadata check: a file that
        // grows after stat can never pull more than the limit into memory.
        // `no_follow` refuses a path swapped to a symlink between stat and open.
        let Ok(text) = read_bounded_utf8(&target, INSTRUCTION_MAX_BYTES, true) else {
            continue;
        };
        let Some(block) = managed_block_lines(&text) else {
            continue;
        };
        let stale = stale_instruction_refs(&block.join("\n"));
        let file = target.to_string_lossy().into_owned();
        if stale.is_empty() {
            files.push(DoctorInstructionFile {
                file,
                status: "ok".to_string(),
                stale,
                remediation: None,
            });
            continue;
        }
        if !remediations.contains(&INSTRUCTION_REMEDIATION.to_string()) {
            remediations.push(INSTRUCTION_REMEDIATION.to_string());
        }
        findings.push(DoctorFinding {
            check: "instructions".to_string(),
            severity: "warn".to_string(),
            code: "instructions-stale".to_string(),
            message: format!(
                "{name}: PDD block references retired items: {}",
                stale.join(", ")
            ),
            path: Some(file.clone()),
            remediation: Some(INSTRUCTION_REMEDIATION.to_string()),
        });
        files.push(DoctorInstructionFile {
            file,
            status: "stale".to_string(),
            stale,
            remediation: Some(INSTRUCTION_REMEDIATION.to_string()),
        });
    }

    let status = if findings.is_empty() { "ok" } else { "warn" }.to_string();
    (
        DoctorInstructionsCheck {
            status,
            files,
            remediations,
        },
        findings,
    )
}

enum BoundaryCheck {
    Ok,
    Symlink(PathBuf),
    NonRegular,
    Unreadable(String),
}

fn check_symlink_within_boundary(file: &Path, boundary: &Path) -> BoundaryCheck {
    let target = file.to_path_buf();
    let stop_at = boundary.to_path_buf();
    let mut current = target.clone();
    loop {
        match fs::symlink_metadata(&current) {
            Ok(st) => {
                if st.file_type().is_symlink() {
                    return BoundaryCheck::Symlink(current);
                }
                if norm_path(&current.to_string_lossy()) == norm_path(&target.to_string_lossy())
                    && !st.file_type().is_file()
                {
                    return BoundaryCheck::NonRegular;
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return BoundaryCheck::Unreadable(e.to_string()),
        }
        if norm_path(&current.to_string_lossy()) == norm_path(&stop_at.to_string_lossy()) {
            break;
        }
        match current.parent() {
            Some(p) if p != current => current = p.to_path_buf(),
            _ => break,
        }
    }
    BoundaryCheck::Ok
}

fn extract_mcp_pdd_bin(entry: &Value) -> (bool, String, Option<String>) {
    static BIN_RE: OnceLock<Regex> = OnceLock::new();
    static BARE_RE: OnceLock<Regex> = OnceLock::new();
    let bin_re = BIN_RE
        .get_or_init(|| Regex::new(r"(?i)(?:^|[\\/])pdd(?:\.(?:mjs|cmd|exe))?$").expect("valid"));
    let bare_re =
        BARE_RE.get_or_init(|| Regex::new(r"(?i)^pdd(?:\.(?:cmd|exe))?$").expect("valid"));

    let Some(obj) = entry.as_object() else {
        return (false, String::new(), None);
    };
    let cmd = obj
        .get("command")
        .and_then(|v| v.as_str())
        .map(str::trim)
        .unwrap_or("")
        .to_string();
    let args: Vec<String> = obj
        .get("args")
        .and_then(|v| v.as_array())
        .map(|arr| {
            arr.iter()
                .map(|v| match v {
                    Value::String(s) => s.clone(),
                    other => other.to_string(),
                })
                .collect()
        })
        .unwrap_or_default();
    let has_mcp = args.iter().any(|a| a == "mcp");
    if let Some(arg_bin) = args.iter().find(|a| bin_re.is_match(a)) {
        return (has_mcp, cmd, Some(arg_bin.clone()));
    }
    if bin_re.is_match(&cmd) || bare_re.is_match(&cmd) {
        return (has_mcp, cmd.clone(), Some(cmd));
    }
    (has_mcp, cmd, None)
}

pub(super) fn check_mcp_health(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    home: &str,
    install_diagnosis: &HostInstallDiagnosis,
) -> (DoctorMcpCheck, Vec<DoctorFinding>) {
    static BARE_RE: OnceLock<Regex> = OnceLock::new();
    let bare_re =
        BARE_RE.get_or_init(|| Regex::new(r"(?i)^pdd(?:\.(?:cmd|exe))?$").expect("valid"));

    let resolve_env_path = |var: &str| -> Option<PathBuf> {
        env.get(var)
            .map(|s| s.trim())
            .filter(|s| !s.is_empty())
            .map(|s| {
                let p = PathBuf::from(s);
                if p.is_absolute() {
                    p
                } else {
                    cwd.join(p)
                }
            })
    };
    let home_path = (!home.is_empty()).then(|| Path::new(home));
    let codex_env = resolve_env_path("CODEX_HOME");
    let claude_env = resolve_env_path("CLAUDE_CONFIG_DIR");

    let codex = codex_env
        .clone()
        .or_else(|| home_path.map(|h| h.join(".codex")));
    let claude_dir = claude_env
        .clone()
        .or_else(|| home_path.map(|h| h.join(".claude")));
    let claude_file = claude_env
        .as_ref()
        .map(|d| d.join(".claude.json"))
        .or_else(|| home_path.map(|h| h.join(".claude.json")));
    let gemini_file = home_path.map(|h| h.join(".gemini/settings.json"));
    let agy_dir = home_path.map(|h| h.join(".gemini/config"));
    let agy_file = agy_dir.as_ref().map(|d| d.join("mcp_config.json"));

    struct McpCand {
        name: &'static str,
        file: PathBuf,
        boundary: PathBuf,
        toml: bool,
    }
    let mut candidates = Vec::new();
    if let Some(c) = codex {
        let f = c.join("config.toml");
        if c.exists() || f.exists() || executable_on_path("codex", env) {
            candidates.push(McpCand {
                name: "Codex",
                file: f,
                boundary: c,
                toml: true,
            });
        }
    }
    if let Some(cf) = claude_file {
        if claude_dir.as_ref().is_some_and(|d| d.exists())
            || cf.exists()
            || executable_on_path("claude", env)
        {
            let boundary = if claude_env.is_some() {
                claude_dir.clone().unwrap_or_else(|| cf.clone())
            } else {
                cf.clone()
            };
            candidates.push(McpCand {
                name: "Claude Code",
                file: cf,
                boundary,
                toml: false,
            });
        }
    }
    if let Some(gf) = gemini_file {
        if gf.exists() || executable_on_path("gemini", env) {
            let boundary = home_path
                .map(|h| h.join(".gemini"))
                .unwrap_or_else(|| gf.clone());
            candidates.push(McpCand {
                name: "Gemini CLI",
                file: gf,
                boundary,
                toml: false,
            });
        }
    }
    if let Some(af) = agy_file {
        if af.exists()
            || home_path.is_some_and(|h| h.join(".gemini/antigravity-cli").exists())
            || executable_on_path("agy", env)
        {
            let boundary = agy_dir.unwrap_or_else(|| af.clone());
            candidates.push(McpCand {
                name: "Antigravity",
                file: af,
                boundary,
                toml: false,
            });
        }
    }

    let current_real = norm_path(&install_diagnosis.current.real_path);
    let mut agents = Vec::new();
    let mut findings = Vec::new();
    let mut remediations = Vec::new();
    let mut rem_seen = HashSet::new();
    let mut add_rem = |r: &str| {
        if rem_seen.insert(r.to_string()) {
            remediations.push(r.to_string());
        }
    };

    for cand in candidates {
        let file_str = cand.file.to_string_lossy().into_owned();
        let short_file = clean_diag_text(&shorten_home_path(&file_str, Some(home)));
        match check_symlink_within_boundary(&cand.file, &cand.boundary) {
            BoundaryCheck::Symlink(sym) => {
                agents.push(DoctorMcpAgent {
                    name: cand.name.to_string(),
                    file: file_str.clone(),
                    status: "symlink".to_string(),
                    configured_bin: None,
                    detail: Some(format!(
                        "{} is a symlink (skipped by pdd setup)",
                        clean_diag_text(&shorten_home_path(&sym.to_string_lossy(), Some(home)))
                    )),
                    remediation: None,
                });
                findings.push(DoctorFinding {
                    check: "mcp".to_string(),
                    severity: "advisory".to_string(),
                    code: "mcp-symlink".to_string(),
                    message: format!(
                        "{} ({short_file}): symlinked config (register PDD MCP manually or use a regular file)",
                        cand.name
                    ),
                    path: Some(file_str),
                    remediation: None,
                });
                continue;
            }
            BoundaryCheck::NonRegular => {
                let fix = format!(
                    "Move or remove non-regular path {short_file}, then run: pdd setup --yes"
                );
                add_rem(&fix);
                agents.push(DoctorMcpAgent {
                    name: cand.name.to_string(),
                    file: file_str.clone(),
                    status: "non-regular".to_string(),
                    configured_bin: None,
                    detail: Some(format!("{short_file} is not a regular file")),
                    remediation: Some(fix.clone()),
                });
                findings.push(DoctorFinding {
                    check: "mcp".to_string(),
                    severity: "error".to_string(),
                    code: "mcp-non-regular".to_string(),
                    message: format!(
                        "{} ({short_file}): config path is not a regular file",
                        cand.name
                    ),
                    path: Some(file_str),
                    remediation: Some(fix),
                });
                continue;
            }
            BoundaryCheck::Unreadable(reason) => {
                let fix = format!("Check file permissions on {short_file}, then run: pdd setup");
                add_rem(&fix);
                let clean_reason = clean_diag_text(&reason);
                agents.push(DoctorMcpAgent {
                    name: cand.name.to_string(),
                    file: file_str.clone(),
                    status: "unreadable".to_string(),
                    configured_bin: None,
                    detail: Some(format!("unreadable ({clean_reason})")),
                    remediation: Some(fix.clone()),
                });
                findings.push(DoctorFinding {
                    check: "mcp".to_string(),
                    severity: "error".to_string(),
                    code: "mcp-unreadable".to_string(),
                    message: format!("{} ({short_file}): unreadable ({clean_reason})", cand.name),
                    path: Some(file_str),
                    remediation: Some(fix),
                });
                continue;
            }
            BoundaryCheck::Ok => {}
        }

        if !cand.file.exists() {
            add_rem("pdd setup --yes");
            agents.push(DoctorMcpAgent {
                name: cand.name.to_string(),
                file: file_str.clone(),
                status: "missing".to_string(),
                configured_bin: None,
                detail: Some("config file not created yet".to_string()),
                remediation: Some("pdd setup --yes".to_string()),
            });
            findings.push(DoctorFinding {
                check: "mcp".to_string(),
                severity: "warn".to_string(),
                code: "mcp-missing".to_string(),
                message: format!("{} ({short_file}): PDD MCP not registered", cand.name),
                path: Some(file_str),
                remediation: Some("pdd setup --yes".to_string()),
            });
            continue;
        }

        let raw = match fs::metadata(&cand.file) {
            Ok(st) if st.len() > MAX_CONFIG_BYTES => {
                let fix = format!("Inspect oversized config {short_file}");
                add_rem(&fix);
                agents.push(DoctorMcpAgent {
                    name: cand.name.to_string(),
                    file: file_str.clone(),
                    status: "unreadable".to_string(),
                    configured_bin: None,
                    detail: Some("config exceeds 2 MiB limit".to_string()),
                    remediation: Some(fix.clone()),
                });
                findings.push(DoctorFinding {
                    check: "mcp".to_string(),
                    severity: "error".to_string(),
                    code: "mcp-unreadable".to_string(),
                    message: format!("{} ({short_file}): config exceeds 2 MiB limit", cand.name),
                    path: Some(file_str),
                    remediation: Some(fix),
                });
                continue;
            }
            Ok(_) => match fs::read_to_string(&cand.file) {
                Ok(s) => s,
                Err(e) => {
                    let fix =
                        format!("Check file permissions on {short_file}, then run: pdd setup");
                    add_rem(&fix);
                    agents.push(DoctorMcpAgent {
                        name: cand.name.to_string(),
                        file: file_str.clone(),
                        status: "unreadable".to_string(),
                        configured_bin: None,
                        detail: Some(clean_diag_text(&e.to_string())),
                        remediation: Some(fix.clone()),
                    });
                    findings.push(DoctorFinding {
                        check: "mcp".to_string(),
                        severity: "error".to_string(),
                        code: "mcp-unreadable".to_string(),
                        message: format!("{} ({short_file}): unreadable", cand.name),
                        path: Some(file_str),
                        remediation: Some(fix),
                    });
                    continue;
                }
            },
            Err(_) => continue,
        };

        let json_text = if cand.toml {
            raw.as_str()
        } else {
            raw.strip_prefix('\u{feff}').unwrap_or(raw.as_str())
        };
        if !cand.toml && json_text.trim().is_empty() {
            let fix = "pdd setup --yes";
            add_rem(fix);
            agents.push(DoctorMcpAgent {
                name: cand.name.to_string(),
                file: file_str.clone(),
                status: "empty".to_string(),
                configured_bin: None,
                detail: Some("empty JSON file (PDD MCP not registered)".to_string()),
                remediation: Some(fix.to_string()),
            });
            findings.push(DoctorFinding {
                check: "mcp".to_string(),
                severity: "warn".to_string(),
                code: "mcp-empty".to_string(),
                message: format!(
                    "{} ({short_file}): empty JSON file (PDD MCP not registered)",
                    cand.name
                ),
                path: Some(file_str),
                remediation: Some(fix.to_string()),
            });
            continue;
        }

        let parsed = if cand.toml {
            parse_toml_to_json(&raw)
        } else {
            serde_json::from_str::<Value>(json_text).map_err(|e| e.to_string())
        };
        let data = match parsed {
            Ok(v) => v,
            Err(_) => {
                let kind_label = if cand.toml { "TOML" } else { "JSON" };
                let fix =
                    format!("Fix malformed {kind_label} in {short_file}, then run: pdd setup");
                add_rem(&fix);
                agents.push(DoctorMcpAgent {
                    name: cand.name.to_string(),
                    file: file_str.clone(),
                    status: "malformed".to_string(),
                    configured_bin: None,
                    detail: Some(format!("malformed {kind_label}")),
                    remediation: Some(fix.clone()),
                });
                findings.push(DoctorFinding {
                    check: "mcp".to_string(),
                    severity: "error".to_string(),
                    code: "mcp-malformed".to_string(),
                    message: format!("{} ({short_file}): malformed {kind_label}", cand.name),
                    path: Some(file_str),
                    remediation: Some(fix),
                });
                continue;
            }
        };

        let key = if cand.toml {
            "mcp_servers"
        } else {
            "mcpServers"
        };
        let Some(root_obj) = data.as_object() else {
            let fix = format!("Fix invalid {key} structure in {short_file}, then run: pdd setup");
            add_rem(&fix);
            agents.push(DoctorMcpAgent {
                name: cand.name.to_string(),
                file: file_str.clone(),
                status: "malformed".to_string(),
                configured_bin: None,
                detail: Some(format!("invalid {key} structure")),
                remediation: Some(fix.clone()),
            });
            findings.push(DoctorFinding {
                check: "mcp".to_string(),
                severity: "error".to_string(),
                code: "mcp-malformed".to_string(),
                message: format!("{} ({short_file}): invalid {key} structure", cand.name),
                path: Some(file_str),
                remediation: Some(fix),
            });
            continue;
        };
        if let Some(sect) = root_obj.get(key) {
            if !sect.is_object() {
                let fix =
                    format!("Fix invalid {key} structure in {short_file}, then run: pdd setup");
                add_rem(&fix);
                agents.push(DoctorMcpAgent {
                    name: cand.name.to_string(),
                    file: file_str.clone(),
                    status: "malformed".to_string(),
                    configured_bin: None,
                    detail: Some(format!("invalid {key} structure")),
                    remediation: Some(fix.clone()),
                });
                findings.push(DoctorFinding {
                    check: "mcp".to_string(),
                    severity: "error".to_string(),
                    code: "mcp-malformed".to_string(),
                    message: format!("{} ({short_file}): invalid {key} structure", cand.name),
                    path: Some(file_str),
                    remediation: Some(fix),
                });
                continue;
            }
        }

        let entry = root_obj
            .get(key)
            .and_then(|v| v.as_object())
            .and_then(|m| m.get("pdd"));
        let Some(entry) = entry else {
            add_rem("pdd setup --yes");
            agents.push(DoctorMcpAgent {
                name: cand.name.to_string(),
                file: file_str.clone(),
                status: "missing".to_string(),
                configured_bin: None,
                detail: Some("pdd MCP entry missing".to_string()),
                remediation: Some("pdd setup --yes".to_string()),
            });
            findings.push(DoctorFinding {
                check: "mcp".to_string(),
                severity: "warn".to_string(),
                code: "mcp-missing".to_string(),
                message: format!("{} ({short_file}): PDD MCP not registered", cand.name),
                path: Some(file_str),
                remediation: Some("pdd setup --yes".to_string()),
            });
            continue;
        };

        let (has_mcp, command, bin) = extract_mcp_pdd_bin(entry);
        let Some(bin_str) = bin.filter(|_| has_mcp && !command.is_empty()) else {
            add_rem("pdd setup --yes");
            let detail = if command.is_empty() {
                "missing command in pdd MCP entry"
            } else {
                "pdd MCP entry does not point to pdd mcp"
            };
            agents.push(DoctorMcpAgent {
                name: cand.name.to_string(),
                file: file_str.clone(),
                status: "stale".to_string(),
                configured_bin: None,
                detail: Some(detail.to_string()),
                remediation: Some("pdd setup --yes".to_string()),
            });
            findings.push(DoctorFinding {
                check: "mcp".to_string(),
                severity: "warn".to_string(),
                code: "mcp-stale".to_string(),
                message: format!("{} ({short_file}): {detail}", cand.name),
                path: Some(file_str),
                remediation: Some("pdd setup --yes".to_string()),
            });
            continue;
        };

        if Path::new(&command).is_absolute()
            && norm_path(&command) != norm_path(&bin_str)
            && !Path::new(&command).exists()
        {
            let detail = format!(
                "command binary missing: {}",
                clean_diag_text(&shorten_home_path(&command, Some(home)))
            );
            add_rem("pdd setup --yes");
            agents.push(DoctorMcpAgent {
                name: cand.name.to_string(),
                file: file_str.clone(),
                status: "stale".to_string(),
                configured_bin: Some(bin_str),
                detail: Some(detail.clone()),
                remediation: Some("pdd setup --yes".to_string()),
            });
            findings.push(DoctorFinding {
                check: "mcp".to_string(),
                severity: "warn".to_string(),
                code: "mcp-stale".to_string(),
                message: format!("{} ({short_file}): {detail}", cand.name),
                path: Some(file_str),
                remediation: Some("pdd setup --yes".to_string()),
            });
            continue;
        }

        if bare_re.is_match(&bin_str) {
            if install_diagnosis.has_conflict
                || !install_diagnosis
                    .path_selected
                    .as_ref()
                    .is_some_and(|p| p.is_current)
            {
                let detail = if install_diagnosis.path_selected.is_none() {
                    format!(
                        "unpinned \"{}\" command but pdd is not on PATH",
                        clean_diag_text(&bin_str)
                    )
                } else {
                    format!(
                        "unpinned \"{}\" command while competing installs exist",
                        clean_diag_text(&bin_str)
                    )
                };
                add_rem("pdd setup --yes");
                agents.push(DoctorMcpAgent {
                    name: cand.name.to_string(),
                    file: file_str.clone(),
                    status: "stale".to_string(),
                    configured_bin: Some(bin_str),
                    detail: Some(detail.clone()),
                    remediation: Some("pdd setup --yes".to_string()),
                });
                findings.push(DoctorFinding {
                    check: "mcp".to_string(),
                    severity: "warn".to_string(),
                    code: "mcp-stale".to_string(),
                    message: format!("{} ({short_file}): {detail}", cand.name),
                    path: Some(file_str),
                    remediation: Some("pdd setup --yes".to_string()),
                });
            } else {
                agents.push(DoctorMcpAgent {
                    name: cand.name.to_string(),
                    file: file_str,
                    status: "ok".to_string(),
                    configured_bin: Some(bin_str),
                    detail: None,
                    remediation: None,
                });
            }
            continue;
        }

        let bin_path = Path::new(&bin_str);
        let exists = bin_path.exists();
        let resolved_real = if exists {
            resolve_canonical_pdd_target(bin_path, env, (!home.is_empty()).then(|| Path::new(home)))
                .real_path
        } else {
            bin_path.to_path_buf()
        };
        let matches_current = exists && norm_path(&resolved_real.to_string_lossy()) == current_real;
        if !matches_current {
            let detail = if exists {
                format!(
                    "points to {} instead of {}",
                    clean_diag_text(&shorten_home_path(&bin_str, Some(home))),
                    clean_diag_text(&shorten_home_path(
                        &install_diagnosis.current.path,
                        Some(home)
                    ))
                )
            } else {
                format!(
                    "points to missing binary {}",
                    clean_diag_text(&shorten_home_path(&bin_str, Some(home)))
                )
            };
            add_rem("pdd setup --yes");
            agents.push(DoctorMcpAgent {
                name: cand.name.to_string(),
                file: file_str.clone(),
                status: "stale".to_string(),
                configured_bin: Some(bin_str),
                detail: Some(detail.clone()),
                remediation: Some("pdd setup --yes".to_string()),
            });
            findings.push(DoctorFinding {
                check: "mcp".to_string(),
                severity: "warn".to_string(),
                code: "mcp-stale".to_string(),
                message: format!("{} ({short_file}): {detail}", cand.name),
                path: Some(file_str),
                remediation: Some("pdd setup --yes".to_string()),
            });
            continue;
        }

        agents.push(DoctorMcpAgent {
            name: cand.name.to_string(),
            file: file_str,
            status: "ok".to_string(),
            configured_bin: Some(bin_str),
            detail: None,
            remediation: None,
        });
    }

    let actionable = findings.iter().filter(|f| f.severity != "advisory").count();
    let status = if actionable > 0 {
        "warn"
    } else if !findings.is_empty() {
        "advisory"
    } else {
        "ok"
    }
    .to_string();
    (
        DoctorMcpCheck {
            status,
            agents,
            remediations,
        },
        findings,
    )
}
