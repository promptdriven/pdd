//! `pdd lint --graph` end to end through the real binary (#3895).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../test/fixtures/arch-graph")
        .join(name)
}

fn copy_dir(from: &Path, to: &Path) {
    fs::create_dir_all(to).expect("mkdir");
    for entry in fs::read_dir(from).expect("read_dir") {
        let entry = entry.expect("entry");
        let target = to.join(entry.file_name());
        if entry.file_type().expect("type").is_dir() {
            copy_dir(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), &target).expect("copy");
        }
    }
}

fn pdd(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(cwd)
        .env("HOME", cwd)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .expect("run pdd")
}

fn git(cwd: &Path, args: &[&str]) {
    let ok = Command::new("git")
        .args(args)
        .current_dir(cwd)
        .status()
        .expect("git")
        .success();
    assert!(ok, "git {args:?}");
}

#[test]
fn graph_prints_the_fixture_graph_with_and_without_git() {
    let dir = tempfile::tempdir().expect("tempdir");
    copy_dir(&fixture("single-app").join("repo"), dir.path());
    let expected =
        fs::read_to_string(fixture("single-app").join("expected.json")).expect("expected");

    let out = pdd(dir.path(), &["lint", "--graph", "--no-git", "--json"]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), expected);

    git(dir.path(), &["init", "-q"]);
    git(dir.path(), &["add", "-A"]);
    let out = pdd(dir.path(), &["lint", "--graph"]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), expected);
}

#[test]
fn graph_refuses_targets_and_other_options() {
    let dir = tempfile::tempdir().expect("tempdir");
    for args in [
        &["lint", "--graph", "prompts"][..],
        &["lint", "--graph", "--diff"][..],
        &["lint", "--graph", "--ai"][..],
    ] {
        let out = pdd(dir.path(), args);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(out.stdout.is_empty(), "{args:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(
                "--graph prints the graph of the whole repository, so it takes no targets. It accepts only --no-git and --json."
            ),
            "{args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}
