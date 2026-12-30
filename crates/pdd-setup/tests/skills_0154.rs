use pdd_setup::skills::{setup_skills, SetupSkillsOptions};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

const EXPECTED_PDD_FILES: &[&str] = &[
    "SKILL.md",
    "references/code-space.md",
    "references/product.md",
    "references/prompting.md",
    "references/review.md",
    "references/screens.md",
    "references/stories.md",
    "examples/cli-service/prompts/loan.prompt.md",
    "examples/cli-service/tests/return-book.json",
    "examples/cli-service/user_stories/return-book.md",
    "examples/interactive-app/prompts/parking-meter.prompt.md",
    "examples/interactive-app/prompts/views/ready__panel.ui.svg",
    "examples/interactive-app/tests/add-parking-time.json",
    "examples/interactive-app/user_stories/add-parking-time.md",
    "examples/multi-part/product/map.md",
];

const EXPECTED_AUTOPILOT_FILES: &[&str] = &[
    "SKILL.md",
    "playbooks/build-and-ship.md",
    "playbooks/review-and-retro.md",
    "playbooks/triage-and-pick.md",
    "templates/REVIEW.md",
    "templates/WORKFLOW.md",
];

#[test]
fn setup_skills_installs_all_canonical_embedded_pdd_and_autopilot_files() {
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

    let canonical_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../skills");
    for (skill, files) in [
        ("pdd", EXPECTED_PDD_FILES),
        ("autopilot", EXPECTED_AUTOPILOT_FILES),
    ] {
        let installed = dest_dir.join(skill);
        let source = canonical_root.join(skill);
        for rel in files {
            let installed_bytes = fs::read(installed.join(rel))
                .unwrap_or_else(|e| panic!("missing installed {skill}/{rel}: {e}"));
            let source_bytes = fs::read(source.join(rel))
                .unwrap_or_else(|e| panic!("missing canonical skills/{skill}/{rel}: {e}"));
            assert_eq!(
                installed_bytes, source_bytes,
                "embedded skill {skill}/{rel} diverged from skills/{skill}/{rel}"
            );
        }
        let skill_md = fs::read_to_string(installed.join("SKILL.md")).unwrap();
        assert!(skill_md.contains(&format!("name: {skill}")));
        assert!(skill_md.contains(&format!("pdd-skills: {}", env!("CARGO_PKG_VERSION"))));
    }

    let ui_md = fs::read_to_string(dest_dir.join("pdd/references/screens.md")).unwrap();
    assert!(ui_md.contains("handle_event"));
    assert!(
        !dest_dir.join("pdd-autopilot").exists(),
        "setup installs autopilot, not retired pdd-autopilot"
    );
}

fn install_embedded(dest_dir: &Path, home: &Path, cwd: &Path) {
    let env = BTreeMap::new();
    let dest_str = dest_dir.to_string_lossy().into_owned();
    let results = setup_skills(&SetupSkillsOptions {
        package_root: None,
        cwd,
        home,
        claude_config_dir: None,
        codex_home: None,
        skills_dir: Some(&dest_str),
        env: &env,
    })
    .expect("setup_skills");
    assert_eq!(results.len(), 1);
    assert!(results[0].error.is_none(), "{:?}", results[0].error);
}

#[test]
fn setup_skills_upgrades_retired_managed_pdd_autopilot_to_autopilot_and_keeps_user_folders() {
    let dir = tempfile::tempdir().expect("tempdir");
    let (cwd, home) = (dir.path().join("p"), dir.path().join("h"));
    fs::create_dir_all(&cwd).unwrap();
    fs::create_dir_all(&home).unwrap();

    let managed_root = dir.path().join("managed");
    let old = managed_root.join("pdd-autopilot");
    fs::create_dir_all(old.join("steps")).unwrap();
    fs::write(old.join("SKILL.md"), "---\nname: pdd-autopilot\n---\nold\n").unwrap();
    fs::write(old.join("steps/handoff.md"), "Merge it.\n").unwrap();
    fs::write(
        old.join(".pdd-skill.json"),
        r#"{"package":"pdd","version":"0.1.68","digest":"old"}"#,
    )
    .unwrap();
    install_embedded(&managed_root, &home, &cwd);
    assert!(
        !old.exists(),
        "retired PDD-managed pdd-autopilot folder must be removed on upgrade to autopilot"
    );
    assert!(managed_root.join("autopilot/SKILL.md").is_file());
    assert!(managed_root
        .join("autopilot/playbooks/triage-and-pick.md")
        .is_file());
    assert!(managed_root.join("pdd/SKILL.md").is_file());

    let user_root = dir.path().join("user");
    let custom = user_root.join("pdd-autopilot");
    fs::create_dir_all(&custom).unwrap();
    fs::write(custom.join("SKILL.md"), "my own autopilot notes\n").unwrap();
    install_embedded(&user_root, &home, &cwd);
    assert_eq!(
        fs::read_to_string(custom.join("SKILL.md")).unwrap(),
        "my own autopilot notes\n"
    );
    assert!(!custom.join(".pdd-skill.json").exists());
    assert!(user_root.join("autopilot/SKILL.md").is_file());
}
