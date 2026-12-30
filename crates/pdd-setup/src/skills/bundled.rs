// Prompt: prompts/cli/skills-install.prompt.md

use sha2::{Digest, Sha256};
use std::fs;
use std::path::{Path, PathBuf};

pub const BUNDLED_VERSION: &str = env!("CARGO_PKG_VERSION");

pub const PDD_SKILL_NAMES: &[&str] = &["pdd", "autopilot"];

pub const RETIRED_SKILL_NAMES: &[&str] = &[
    "pdd-autopilot",
    "pdd-check",
    "pdd-merge",
    "pdd-setup",
    "pdd-prompting",
    "pdd-small-change",
    "pdd-bug",
    "pdd-feature",
    "pdd-product",
    "pdd-graph",
];

const EMBEDDED_PDD_FILES: &[(&str, &[u8])] = &[
    (
        "SKILL.md",
        include_str!("../../../../skills/pdd/SKILL.md").as_bytes(),
    ),
    (
        "references/code-space.md",
        include_str!("../../../../skills/pdd/references/code-space.md").as_bytes(),
    ),
    (
        "references/product.md",
        include_str!("../../../../skills/pdd/references/product.md").as_bytes(),
    ),
    (
        "references/prompting.md",
        include_str!("../../../../skills/pdd/references/prompting.md").as_bytes(),
    ),
    (
        "references/review.md",
        include_str!("../../../../skills/pdd/references/review.md").as_bytes(),
    ),
    (
        "references/screens.md",
        include_str!("../../../../skills/pdd/references/screens.md").as_bytes(),
    ),
    (
        "references/stories.md",
        include_str!("../../../../skills/pdd/references/stories.md").as_bytes(),
    ),
    (
        "examples/cli-service/prompts/loan.prompt.md",
        include_str!("../../../../skills/pdd/examples/cli-service/prompts/loan.prompt.md")
            .as_bytes(),
    ),
    (
        "examples/cli-service/tests/return-book.json",
        include_str!("../../../../skills/pdd/examples/cli-service/tests/return-book.json")
            .as_bytes(),
    ),
    (
        "examples/cli-service/user_stories/return-book.md",
        include_str!("../../../../skills/pdd/examples/cli-service/user_stories/return-book.md")
            .as_bytes(),
    ),
    (
        "examples/interactive-app/prompts/parking-meter.prompt.md",
        include_str!(
            "../../../../skills/pdd/examples/interactive-app/prompts/parking-meter.prompt.md"
        )
        .as_bytes(),
    ),
    (
        "examples/interactive-app/prompts/views/ready__panel.ui.svg",
        include_str!(
            "../../../../skills/pdd/examples/interactive-app/prompts/views/ready__panel.ui.svg"
        )
        .as_bytes(),
    ),
    (
        "examples/interactive-app/tests/add-parking-time.json",
        include_str!("../../../../skills/pdd/examples/interactive-app/tests/add-parking-time.json")
            .as_bytes(),
    ),
    (
        "examples/interactive-app/user_stories/add-parking-time.md",
        include_str!(
            "../../../../skills/pdd/examples/interactive-app/user_stories/add-parking-time.md"
        )
        .as_bytes(),
    ),
    (
        "examples/multi-part/product/map.md",
        include_str!("../../../../skills/pdd/examples/multi-part/product/map.md").as_bytes(),
    ),
];

const EMBEDDED_AUTOPILOT_FILES: &[(&str, &[u8])] = &[
    (
        "SKILL.md",
        include_str!("../../../../skills/autopilot/SKILL.md").as_bytes(),
    ),
    (
        "playbooks/build-and-ship.md",
        include_str!("../../../../skills/autopilot/playbooks/build-and-ship.md").as_bytes(),
    ),
    (
        "playbooks/review-and-retro.md",
        include_str!("../../../../skills/autopilot/playbooks/review-and-retro.md").as_bytes(),
    ),
    (
        "playbooks/triage-and-pick.md",
        include_str!("../../../../skills/autopilot/playbooks/triage-and-pick.md").as_bytes(),
    ),
    (
        "templates/PRD.md",
        include_str!("../../../../skills/autopilot/templates/PRD.md").as_bytes(),
    ),
    (
        "templates/REVIEW.md",
        include_str!("../../../../skills/autopilot/templates/REVIEW.md").as_bytes(),
    ),
    (
        "templates/WORKFLOW.md",
        include_str!("../../../../skills/autopilot/templates/WORKFLOW.md").as_bytes(),
    ),
];

#[derive(Debug, Clone)]
pub(crate) enum SkillPayload {
    DiskDir(PathBuf),
    Embedded(&'static [(&'static str, &'static [u8])]),
}

#[derive(Debug, Clone)]
pub(crate) struct BundledSkill {
    pub(crate) name: String,
    pub(crate) payload: SkillPayload,
    pub(crate) digest: String,
}

#[derive(Debug, Clone)]
pub(crate) struct BundledBundle {
    pub(crate) version: String,
    pub(crate) skills: Vec<BundledSkill>,
}

pub(crate) fn digest_dir(dir: &Path) -> Result<String, String> {
    let mut files = Vec::new();
    collect_relative_files(dir, "", &mut files)?;
    files.sort();
    let mut hasher = Sha256::new();
    for rel in files {
        hasher.update(rel.as_bytes());
        hasher.update(b"\0");
        let bytes = fs::read(dir.join(&rel))
            .map_err(|e| format!("read {}: {e}", dir.join(&rel).display()))?;
        hasher.update(&bytes);
        hasher.update(b"\0");
    }
    Ok(hex::encode(hasher.finalize()))
}

fn digest_embedded(entries: &[(&str, &[u8])]) -> String {
    let mut sorted: Vec<(&str, &[u8])> = entries.to_vec();
    sorted.sort_by_key(|(rel, _)| *rel);
    let mut hasher = Sha256::new();
    for (rel, bytes) in sorted {
        hasher.update(rel.as_bytes());
        hasher.update(b"\0");
        hasher.update(bytes);
        hasher.update(b"\0");
    }
    hex::encode(hasher.finalize())
}

fn collect_relative_files(dir: &Path, prefix: &str, out: &mut Vec<String>) -> Result<(), String> {
    let entries = fs::read_dir(dir).map_err(|e| format!("readdir {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("readdir entry: {e}"))?;
        let name = entry.file_name().to_string_lossy().into_owned();
        let path = entry.path();
        let ft = entry
            .file_type()
            .map_err(|e| format!("filetype {}: {e}", path.display()))?;
        let rel = if prefix.is_empty() {
            name
        } else {
            format!("{prefix}{name}")
        };
        if ft.is_dir() {
            collect_relative_files(&path, &format!("{rel}/"), out)?;
        } else {
            out.push(rel);
        }
    }
    Ok(())
}

pub(crate) fn read_package_version(package_root: Option<&Path>) -> String {
    if let Some(root) = package_root {
        if let Ok(raw) = fs::read_to_string(root.join("package.json")) {
            if let Ok(val) = serde_json::from_str::<serde_json::Value>(&raw) {
                if let Some(v) = val.get("version").and_then(|v| v.as_str()) {
                    if !v.is_empty() {
                        return v.to_string();
                    }
                }
            }
        }
    }
    BUNDLED_VERSION.to_string()
}

pub(crate) fn load_bundled_skills(package_root: Option<&Path>) -> Result<BundledBundle, String> {
    let version = read_package_version(package_root);
    let mut skills = Vec::new();
    for &name in PDD_SKILL_NAMES {
        if let Some(root) = package_root {
            let src = root.join("skills").join(name);
            if src.join("SKILL.md").is_file() {
                let sum = digest_dir(&src)?;
                skills.push(BundledSkill {
                    name: name.to_string(),
                    payload: SkillPayload::DiskDir(src),
                    digest: sum,
                });
                continue;
            }
        }
        let embedded = match name {
            "pdd" => EMBEDDED_PDD_FILES,
            "autopilot" => EMBEDDED_AUTOPILOT_FILES,
            _ => continue,
        };
        skills.push(BundledSkill {
            name: name.to_string(),
            payload: SkillPayload::Embedded(embedded),
            digest: digest_embedded(embedded),
        });
    }
    Ok(BundledBundle { version, skills })
}

pub(crate) fn write_skill_payload(payload: &SkillPayload, dest: &Path) -> Result<(), String> {
    match payload {
        SkillPayload::DiskDir(src) => copy_dir_recursive(src, dest),
        SkillPayload::Embedded(entries) => {
            fs::create_dir_all(dest).map_err(|e| format!("mkdir {}: {e}", dest.display()))?;
            for (rel, bytes) in *entries {
                let target = dest.join(rel);
                if let Some(parent) = target.parent() {
                    fs::create_dir_all(parent)
                        .map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
                }
                fs::write(&target, bytes)
                    .map_err(|e| format!("write {}: {e}", target.display()))?;
            }
            Ok(())
        }
    }
}

fn copy_dir_recursive(src: &Path, dst: &Path) -> Result<(), String> {
    fs::create_dir_all(dst).map_err(|e| format!("mkdir {}: {e}", dst.display()))?;
    for entry in fs::read_dir(src).map_err(|e| format!("readdir {}: {e}", src.display()))? {
        let entry = entry.map_err(|e| format!("readdir entry: {e}"))?;
        let from = entry.path();
        let to = dst.join(entry.file_name());
        let ft = entry
            .file_type()
            .map_err(|e| format!("filetype {}: {e}", from.display()))?;
        if ft.is_dir() {
            copy_dir_recursive(&from, &to)?;
        } else {
            fs::copy(&from, &to)
                .map_err(|e| format!("copy {} -> {}: {e}", from.display(), to.display()))?;
        }
    }
    Ok(())
}
