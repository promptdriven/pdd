//! #3944: `pdd lint --max-warnings N` and `--fail-on-warning` fail when there are too many
//! warnings, and with a limit `--json` reports the count and the limit.

use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::{Command, Output};

/// Two prompts that depend on each other: 0 errors and 1 warning (`prompt-dependency-cycle`).
fn repo_with_one_warning() -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("tempdir");
    let prompts = dir.path().join("prompts");
    fs::create_dir_all(&prompts).expect("mkdir");
    for (name, other) in [("a", "b"), ("b", "a")] {
        fs::write(
            prompts.join(format!("{name}.prompt.md")),
            format!(
                "# {name}\n\nDoes {name}.\n\n## Dependencies\n\n- [{other}]({other}.prompt.md)\n"
            ),
        )
        .expect("write prompt");
    }
    dir
}

fn lint(root: &Path, extra: &[&str]) -> Output {
    let mut args = vec!["lint", "--no-git"];
    args.extend_from_slice(extra);
    pdd(root, &args)
}

fn pdd(root: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(root)
        .env("HOME", root)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .expect("run pdd")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

#[test]
fn warnings_pass_by_default_and_under_the_limit() {
    let dir = repo_with_one_warning();
    let out = lint(dir.path(), &[]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    assert!(text(&out.stdout).contains("(0 errors, 1 warning)"));

    let out = lint(dir.path(), &["--max-warnings", "1"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
}

#[test]
fn too_many_warnings_fail_with_exit_1() {
    let dir = repo_with_one_warning();
    for args in [&["--max-warnings", "0"][..], &["--fail-on-warning"][..]] {
        let out = lint(dir.path(), args);
        assert_eq!(out.status.code(), Some(1), "{args:?}");
        assert!(
            text(&out.stdout).contains("Lint FAILED"),
            "{args:?}: {}",
            text(&out.stdout)
        );
        assert!(
            text(&out.stderr).contains("Too many warnings: 1, and --max-warnings allows 0."),
            "{args:?}: {}",
            text(&out.stderr)
        );
    }
}

#[test]
fn json_reports_the_warning_count_and_limit_only_with_a_limit() {
    let dir = repo_with_one_warning();
    let out = lint(dir.path(), &["--json"]);
    let json: Value = serde_json::from_slice(&out.stdout).expect("json");
    assert!(json.get("warning_count").is_none());
    assert!(json.get("max_warnings").is_none());

    let out = lint(dir.path(), &["--max-warnings", "5", "--json"]);
    assert_eq!(out.status.code(), Some(0));
    let json: Value = serde_json::from_slice(&out.stdout).expect("json");
    assert_eq!(json["ok"], true);
    assert_eq!(json["warning_count"], 1);
    assert_eq!(json["max_warnings"], 5);

    let out = lint(dir.path(), &["--fail-on-warning", "--json"]);
    assert_eq!(out.status.code(), Some(1));
    let json: Value = serde_json::from_slice(&out.stdout).expect("json");
    assert_eq!(json["ok"], false);
    assert_eq!(json["exit_code"], 1);
    assert_eq!(json["warning_count"], 1);
    assert_eq!(json["max_warnings"], 0);
}

#[test]
fn bad_combinations_exit_2() {
    let dir = repo_with_one_warning();
    for (args, message) in [
        (
            &["lint", "--fail-on-warning", "--max-warnings", "3"][..],
            "Use either --fail-on-warning or --max-warnings N, not both.",
        ),
        (
            &["lint", "--remote", "--fail-on-warning"][..],
            "Use --max-warnings and --fail-on-warning only with offline pdd lint.",
        ),
        (
            &["lint", "--ai", "--max-warnings", "0"][..],
            "pdd lint --ai accepts target paths",
        ),
        (
            &["lint", "--max-warnings", "-1"][..],
            "Unsupported command or options",
        ),
    ] {
        let out = pdd(dir.path(), args);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(
            text(&out.stderr).contains(message),
            "{args:?}: {}",
            text(&out.stderr)
        );
    }
}
