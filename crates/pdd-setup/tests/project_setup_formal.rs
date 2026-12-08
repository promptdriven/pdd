use pdd_setup::project::{
    preview_repository_setup, setup_project_with_env, InstructionChange, PDD_BLOCK,
};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;

fn env(root: &Path) -> BTreeMap<String, String> {
    [("HOME", root.join("home")), ("PATH", root.join("bin"))]
        .into_iter()
        .map(|(key, value)| (key.into(), value.to_string_lossy().into_owned()))
        .collect()
}

#[test]
fn markers_require_exactly_one_ordered_pair_and_preserve_surrounding_bytes() {
    let repo = tempfile::tempdir().unwrap();
    let agents = repo.path().join("AGENTS.md");
    let claude = repo.path().join("CLAUDE.md");
    let env = env(repo.path());
    let start = "<!-- pdd:start -->";
    let end = "<!-- pdd:end -->";
    // Exercise every marker sequence of length 0 to 4 with LF and CRLF.
    for eol in ["\n", "\r\n"] {
        for count in 0..=4 {
            for mask in 0..(1 << count) {
                let mut before = b"prefix \xff\n".to_vec();
                for n in 0..count {
                    let marker = if mask & (1 << n) == 0 { start } else { end };
                    before.extend(format!("{marker}{eol}").bytes());
                }
                before.extend(b"suffix\r");
                fs::write(&agents, b"unchanged if planning fails").unwrap();
                fs::write(&claude, &before).unwrap();
                let result = setup_project_with_env(repo.path(), &env);
                if count == 0 || (count == 2 && mask == 2) {
                    result.unwrap();
                    let after = fs::read(&claude).unwrap();
                    let mut expected = b"prefix \xff\n".to_vec();
                    if count == 0 {
                        expected.extend(b"suffix\r\n\r\n");
                        expected.extend(PDD_BLOCK.replace('\n', "\r\n").bytes());
                        expected.extend(b"\r\n");
                    } else {
                        expected.extend(PDD_BLOCK.replace('\n', eol).bytes());
                        expected.extend(eol.bytes());
                        expected.extend(b"suffix\r");
                    }
                    assert_eq!(after, expected);
                    assert!(!setup_project_with_env(repo.path(), &env).unwrap().changed);
                } else {
                    let error = result.unwrap_err();
                    for fragment in ["CLAUDE.md", "Invariant:", "Fix:", "Rerun: pdd init"] {
                        assert!(error.contains(fragment), "{error}");
                    }
                    assert_eq!(fs::read(&claude).unwrap(), before);
                    assert_eq!(fs::read(&agents).unwrap(), b"unchanged if planning fails");
                }
            }
        }
    }
}

#[cfg(unix)]
#[test]
fn preview_resolves_targets_and_revalidates_even_unchanged_inputs() {
    use std::os::unix::fs::{symlink, MetadataExt, PermissionsExt};

    let repo = tempfile::tempdir().unwrap();
    let root = repo.path();
    assert!(Command::new("git")
        .args(["init", "-q"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    let env = env(root);
    let agents = root.join("AGENTS.md");
    let claude = root.join("CLAUDE.md");
    let team = root.join("docs/team.md");
    fs::create_dir(team.parent().unwrap()).unwrap();
    fs::write(&team, b"# Team\r\n").unwrap();
    fs::set_permissions(&team, fs::Permissions::from_mode(0o640)).unwrap();
    symlink("docs/team.md", &agents).unwrap();
    symlink("docs/team.md", &claude).unwrap();
    let preview = preview_repository_setup(team.parent().unwrap(), &env)
        .unwrap()
        .unwrap();
    assert_eq!(
        preview.changes().collect::<Vec<_>>(),
        vec![(InstructionChange::Update, Path::new("docs/team.md"))]
    );
    assert_eq!(fs::read(&team).unwrap(), b"# Team\r\n");
    fs::remove_file(&claude).unwrap();
    symlink("AGENTS.md", &claude).unwrap();
    assert!(preview
        .apply(root, &env)
        .unwrap_err()
        .contains("changed after the preview"));
    assert_eq!(fs::read(&team).unwrap(), b"# Team\r\n");

    let preview = preview_repository_setup(root, &env).unwrap().unwrap();
    let applied = preview.apply(root, &env).unwrap();
    assert_eq!(
        applied.updated_files,
        vec![fs::canonicalize(&team).unwrap()]
    );
    assert_eq!(fs::read_link(&agents).unwrap(), Path::new("docs/team.md"));
    assert_eq!(fs::read_link(&claude).unwrap(), Path::new("AGENTS.md"));
    let metadata = fs::metadata(&team).unwrap();
    assert_eq!(metadata.mode() & 0o777, 0o640);
    assert_eq!(
        fs::read_to_string(&team).unwrap(),
        format!("# Team\r\n\r\n{}\r\n", PDD_BLOCK.replace('\n', "\r\n"))
    );

    fs::remove_file(&claude).unwrap();
    let claude_home = root.join("claude-config");
    fs::create_dir(&claude_home).unwrap();
    fs::write(claude_home.join("settings.json"), b"{}").unwrap();
    let mut env = env;
    env.insert(
        "CLAUDE_CONFIG_DIR".into(),
        claude_home.display().to_string(),
    );
    let preview = preview_repository_setup(root, &env).unwrap().unwrap();
    assert_eq!(
        preview.changes().collect::<Vec<_>>(),
        vec![(InstructionChange::Create, Path::new("CLAUDE.md"))]
    );
    fs::write(&team, format!("{PDD_BLOCK}\n")).unwrap();
    assert!(preview.apply(root, &env).is_err());
    assert!(!claude.exists());
    let preview = preview_repository_setup(root, &env).unwrap().unwrap();
    preview.apply(root, &env).unwrap();
    assert_eq!(fs::metadata(&claude).unwrap().mode() & 0o777, 0o644);
    let inode = fs::metadata(&team).unwrap().ino();
    let preview = preview_repository_setup(root, &env).unwrap().unwrap();
    assert_eq!(preview.changes().count(), 0);
    assert!(!preview.apply(root, &env).unwrap().changed);
    assert_eq!(fs::metadata(&team).unwrap().ino(), inode);
}

#[cfg(unix)]
#[test]
fn unsafe_second_target_prevents_all_writes() {
    use std::os::unix::fs::symlink;

    let sandbox = tempfile::tempdir().unwrap();
    let root = sandbox.path().join("worktree");
    fs::create_dir(&root).unwrap();
    let outside = sandbox.path().join("outside.md");
    fs::write(&outside, b"outside instructions").unwrap();
    let claude = root.join("CLAUDE.md");
    let env = env(&root);
    for to in [&outside, &root.join("missing.md")] {
        symlink(to, &claude).unwrap();
        let error = setup_project_with_env(&root, &env).unwrap_err();
        for fragment in [
            "CLAUDE.md",
            "symbolic link",
            "Invariant:",
            "Fix:",
            "pdd init",
        ] {
            assert!(error.contains(fragment), "{error}");
        }
        assert!(!root.join("AGENTS.md").exists());
        fs::remove_file(&claude).unwrap();
    }
    fs::create_dir(&claude).unwrap();
    let error = setup_project_with_env(&root, &env).unwrap_err();
    assert!(error.contains("not a regular file"), "{error}");
    assert!(!root.join("AGENTS.md").exists());
    assert_eq!(fs::read(&outside).unwrap(), b"outside instructions");
}
