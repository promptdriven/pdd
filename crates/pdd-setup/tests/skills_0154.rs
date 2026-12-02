use pdd_setup::skills::{setup_skills, SetupSkillsOptions};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

const EXPECTED_SKILL_FILES: &[&str] = &[
    "SKILL.md",
    "references/BREAK-IT.md",
    "references/PROMPT-REVIEW-RULES.md",
    "references/SOLVE.md",
    "references/adversarial-audit.md",
    "references/design-craft.md",
    "references/formal.md",
    "references/ports-and-cli.md",
    "references/product.md",
    "references/prompting.md",
    "references/review/abuse.md",
    "references/review/contract.md",
    "references/review/design.md",
    "references/review/interfaces.md",
    "references/review/trace.md",
    "references/stories.md",
    "references/ui-and-screens.md",
    "references/verification.md",
];

#[test]
fn setup_skills_installs_all_0157_embedded_skill_files() {
    let dir = tempfile::tempdir().expect("tempdir");
    let cwd = dir.path().join("project");
    let home = dir.path().join("home");
    let dest_dir = dir.path().join("installed");
    fs::create_dir_all(&cwd).unwrap();
    fs::create_dir_all(&home).unwrap();

    let env = BTreeMap::new();
    let dest_str = dest_dir.to_string_lossy().into_owned();
    let results = setup_skills(&SetupSkillsOptions {
        package_root: None,
        cwd: &cwd,
        home: &home,
        claude_config_dir: None,
        codex_home: None,
        skills_dir: Some(&dest_str),
        env: &env,
    })
    .expect("setup_skills");
    assert_eq!(results.len(), 1);
    assert!(results[0].error.is_none(), "{:?}", results[0].error);

    let asset_skills = Path::new(env!("CARGO_MANIFEST_DIR")).join("assets/skills/pdd");
    let installed_pdd = dest_dir.join("pdd");
    for rel in EXPECTED_SKILL_FILES {
        let installed_bytes = fs::read(installed_pdd.join(rel))
            .unwrap_or_else(|e| panic!("missing installed skill file {rel}: {e}"));
        let source_bytes = fs::read(asset_skills.join(rel))
            .unwrap_or_else(|e| panic!("missing asset skill file {rel}: {e}"));
        assert_eq!(
            installed_bytes, source_bytes,
            "embedded skill {rel} diverged from assets/skills/pdd/{rel}"
        );
    }

    let skill_md = fs::read_to_string(installed_pdd.join("SKILL.md")).unwrap();
    assert!(skill_md.contains(&format!("pdd-skills: {}", env!("CARGO_PKG_VERSION"))));
    let ui_md = fs::read_to_string(installed_pdd.join("references/ui-and-screens.md")).unwrap();
    assert!(ui_md.contains("handle_event"));
    assert!(ui_md.contains("Browser event payload shapes"));
    assert!(ui_md.contains("design-craft.md"));
}
