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
}

fn relative_files(dir: &Path) -> Vec<String> {
    fn walk(dir: &Path, prefix: &str, out: &mut Vec<String>) {
        for entry in fs::read_dir(dir).unwrap_or_else(|e| panic!("read {}: {e}", dir.display())) {
            let entry = entry.unwrap();
            let name = entry.file_name().to_string_lossy().into_owned();
            let rel = format!("{prefix}{name}");
            if entry.file_type().unwrap().is_dir() {
                walk(&entry.path(), &format!("{rel}/"), out);
            } else {
                out.push(rel);
            }
        }
    }
    let mut out = Vec::new();
    walk(dir, "", &mut out);
    out.sort();
    out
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
fn pdd_autopilot_skill_mirror_matches_source_and_installs_every_file() {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let source = manifest.join("../../skills/pdd-autopilot");
    let assets = manifest.join("assets/skills/pdd-autopilot");
    let files = relative_files(&source);
    assert!(files.contains(&"SKILL.md".to_string()));
    assert_eq!(files, relative_files(&assets), "file lists differ");
    for rel in &files {
        assert!(
            fs::read(source.join(rel)).unwrap() == fs::read(assets.join(rel)).unwrap(),
            "assets/skills/pdd-autopilot/{rel} differs from skills/pdd-autopilot/{rel}"
        );
    }

    let dir = tempfile::tempdir().expect("tempdir");
    let (cwd, home, dest) = (
        dir.path().join("p"),
        dir.path().join("h"),
        dir.path().join("d"),
    );
    fs::create_dir_all(&cwd).unwrap();
    fs::create_dir_all(&home).unwrap();
    install_embedded(&dest, &home, &cwd);

    let installed = dest.join("pdd-autopilot");
    let mut installed_files = relative_files(&installed);
    installed_files.retain(|rel| rel != ".pdd-skill.json");
    assert_eq!(installed_files, files, "embedded file list is incomplete");
    for rel in &files {
        assert!(
            fs::read(installed.join(rel)).unwrap() == fs::read(assets.join(rel)).unwrap(),
            "installed {rel} differs from the asset"
        );
    }
    let skill_md = fs::read_to_string(installed.join("SKILL.md")).unwrap();
    assert!(skill_md.contains("name: pdd-autopilot"));
    assert!(skill_md.contains(&format!("pdd-skills: {}", env!("CARGO_PKG_VERSION"))));
    assert!(dest.join("pdd/SKILL.md").is_file());
}

#[test]
fn setup_skills_replaces_an_old_managed_pdd_autopilot_copy_and_keeps_user_folders() {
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
        r#"{"package":"pdd","version":"0.1.28","digest":"old"}"#,
    )
    .unwrap();
    install_embedded(&managed_root, &home, &cwd);
    assert!(!old.join("steps").exists(), "old managed files must go");
    assert!(old.join("playbooks/triage.md").is_file());
    let marker: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(old.join(".pdd-skill.json")).unwrap()).unwrap();
    assert_eq!(marker["version"], env!("CARGO_PKG_VERSION"));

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
}
