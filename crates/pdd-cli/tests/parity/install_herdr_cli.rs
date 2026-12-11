//! End-to-end CLI tests for `pdd install herdr [--dry-run] [--json]` with zero network calls.

use pdd_cli::render_completion;
use pdd_setup::install::tool::{HERDR_UNIX_INSTALL_COMMAND, HERDR_WINDOWS_INSTALL_COMMAND};
use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::tempdir;

struct Out {
    code: i32,
    stdout: String,
    stderr: String,
}

fn run_pdd_isolated(cwd: &Path, home: &Path, path_env: &str, args: &[&str]) -> Out {
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(cwd)
        .env("HOME", home)
        .env("PATH", path_env)
        .env("PDD_STATE_DIR", home.join("state"))
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .output()
        .unwrap();
    Out {
        code: out.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
    }
}

#[cfg(unix)]
fn write_mock_herdr(dir: &Path, version_text: &str) -> PathBuf {
    use std::os::unix::fs::PermissionsExt;
    fs::create_dir_all(dir).unwrap();
    let bin = dir.join("herdr");
    fs::write(&bin, format!("#!/bin/sh\necho '{version_text}'\n")).unwrap();
    fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).unwrap();
    bin
}

#[test]
fn install_help_and_completion_surface_herdr() {
    let tmp = tempdir().unwrap();
    let empty_bin = tmp.path().join("empty-bin");
    fs::create_dir_all(&empty_bin).unwrap();

    for args in [
        &["install", "--help"][..],
        &["install", "-h"],
        &["install", "herdr", "--help"],
        &["help", "install"],
    ] {
        let out = run_pdd_isolated(tmp.path(), tmp.path(), &empty_bin.to_string_lossy(), args);
        assert_eq!(out.code, 0, "{args:?}: stderr={}", out.stderr);
        assert_eq!(out.stderr, "", "{args:?}");
        assert!(
            out.stdout
                .contains("pdd install <tool> [--yes] [--dry-run] [--json]"),
            "{args:?}: {}",
            out.stdout
        );
        assert!(out.stdout.contains("herdr"), "{args:?}: {}", out.stdout);
        for line in out.stdout.lines() {
            assert!(
                line.chars().count() <= 80,
                "{args:?}: line > 80 cols: {line:?}"
            );
        }
    }

    let bash = render_completion("bash").unwrap();
    let zsh = render_completion("zsh").unwrap();
    assert!(bash.contains("install) choices='"));
    assert!(bash.contains("herdr"));
    assert!(zsh.contains("install) choices=("));
    assert!(zsh.contains("herdr"));
}

#[test]
fn install_missing_or_unknown_tool_exits_2_plain_and_json() {
    let tmp = tempdir().unwrap();
    let empty_bin = tmp.path().join("empty-bin");
    fs::create_dir_all(&empty_bin).unwrap();
    let path_str = empty_bin.to_string_lossy().into_owned();

    // Missing tool (plain)
    let missing = run_pdd_isolated(tmp.path(), tmp.path(), &path_str, &["install"]);
    assert_eq!(missing.code, 2);
    assert_eq!(missing.stdout, "");
    assert!(
        missing.stderr.contains("herdr"),
        "stderr={}",
        missing.stderr
    );

    // Missing tool (--json)
    let missing_json = run_pdd_isolated(tmp.path(), tmp.path(), &path_str, &["install", "--json"]);
    assert_eq!(missing_json.code, 2);
    assert_eq!(missing_json.stderr, "");
    let parsed_missing: Value = serde_json::from_str(&missing_json.stdout).unwrap();
    assert_eq!(parsed_missing["ok"], false);
    assert_eq!(parsed_missing["tool"], Value::Null);
    assert_eq!(
        parsed_missing["supported_tools"],
        serde_json::json!(["herdr"])
    );

    // Unknown tool (plain)
    let unknown = run_pdd_isolated(
        tmp.path(),
        tmp.path(),
        &path_str,
        &["install", "not-a-tool"],
    );
    assert_eq!(unknown.code, 2);
    assert_eq!(unknown.stdout, "");
    assert!(
        unknown.stderr.contains("not-a-tool"),
        "stderr={}",
        unknown.stderr
    );
    assert!(
        unknown.stderr.contains("herdr"),
        "stderr={}",
        unknown.stderr
    );

    // Unknown tool (--json)
    let unknown_json = run_pdd_isolated(
        tmp.path(),
        tmp.path(),
        &path_str,
        &["install", "not-a-tool", "--json"],
    );
    assert_eq!(unknown_json.code, 2);
    assert_eq!(unknown_json.stderr, "");
    let parsed_unknown: Value = serde_json::from_str(&unknown_json.stdout).unwrap();
    assert_eq!(parsed_unknown["ok"], false);
    assert_eq!(parsed_unknown["tool"], "not-a-tool");
    assert_eq!(
        parsed_unknown["supported_tools"],
        serde_json::json!(["herdr"])
    );
    assert!(parsed_unknown["error"]
        .as_str()
        .unwrap()
        .contains("not-a-tool"));
}

#[test]
fn install_herdr_dry_run_plain_and_json_never_executes_installer() {
    let tmp = tempdir().unwrap();
    let empty_bin = tmp.path().join("empty-bin");
    fs::create_dir_all(&empty_bin).unwrap();
    let path_str = empty_bin.to_string_lossy().into_owned();

    let expected_cmd = if cfg!(target_os = "windows") {
        HERDR_WINDOWS_INSTALL_COMMAND
    } else {
        HERDR_UNIX_INSTALL_COMMAND
    };
    assert!(!expected_cmd.contains("| sh"), "{expected_cmd}");
    assert!(!expected_cmd.contains("| iex"), "{expected_cmd}");
    let expected_platform = if cfg!(target_os = "macos") {
        "macos"
    } else if cfg!(target_os = "windows") {
        "windows"
    } else {
        "linux"
    };

    let dry = run_pdd_isolated(
        tmp.path(),
        tmp.path(),
        &path_str,
        &["install", "herdr", "--dry-run"],
    );
    assert_eq!(dry.code, 0, "stderr={}", dry.stderr);
    assert_eq!(dry.stderr, "");
    assert!(dry.stdout.contains(expected_cmd), "stdout={}", dry.stdout);
    assert!(
        dry.stdout.contains("not installed"),
        "stdout={}",
        dry.stdout
    );

    // Case-insensitive tool normalization + --dry-run --json
    let dry_json = run_pdd_isolated(
        tmp.path(),
        tmp.path(),
        &path_str,
        &["install", "HeRdR", "--dry-run", "--json"],
    );
    assert_eq!(dry_json.code, 0, "stderr={}", dry_json.stderr);
    assert_eq!(dry_json.stderr, "");
    let parsed: Value = serde_json::from_str(&dry_json.stdout).unwrap();
    assert_eq!(parsed["ok"], true);
    assert_eq!(parsed["tool"], "herdr");
    assert_eq!(parsed["installed"], false);
    assert_eq!(parsed["version"], Value::Null);
    assert_eq!(parsed["path"], Value::Null);
    assert_eq!(parsed["platform"], expected_platform);
    assert_eq!(parsed["command"], expected_cmd);
    assert_eq!(parsed["executed"], false);
}

#[cfg(unix)]
#[test]
fn install_herdr_already_installed_on_isolated_path_and_local_bin() {
    let tmp = tempdir().unwrap();
    let mock_bin = tmp.path().join("mock-bin");
    let herdr_path = write_mock_herdr(&mock_bin, "herdr 0.9.5");
    let path_str = mock_bin.to_string_lossy().into_owned();

    // 1. Plain invocation when already installed on PATH -> exit 0, hints `herdr update`, never runs installer.
    let plain = run_pdd_isolated(tmp.path(), tmp.path(), &path_str, &["install", "herdr"]);
    assert_eq!(plain.code, 0, "stderr={}", plain.stderr);
    assert_eq!(plain.stderr, "");
    assert!(
        plain
            .stdout
            .contains(&herdr_path.to_string_lossy().into_owned()),
        "stdout={}",
        plain.stdout
    );
    assert!(
        plain.stdout.contains("herdr 0.9.5"),
        "stdout={}",
        plain.stdout
    );
    assert!(
        plain.stdout.contains("herdr update"),
        "stdout={}",
        plain.stdout
    );

    // 2. JSON invocation when already installed -> executed: false, installed: true.
    let json_out = run_pdd_isolated(
        tmp.path(),
        tmp.path(),
        &path_str,
        &["install", "herdr", "--json"],
    );
    assert_eq!(json_out.code, 0, "stderr={}", json_out.stderr);
    assert_eq!(json_out.stderr, "");
    let parsed: Value = serde_json::from_str(&json_out.stdout).unwrap();
    assert_eq!(parsed["ok"], true);
    assert_eq!(parsed["tool"], "herdr");
    assert_eq!(parsed["installed"], true);
    assert_eq!(parsed["version"], "herdr 0.9.5");
    assert_eq!(parsed["path"], herdr_path.to_string_lossy().as_ref());
    assert_eq!(parsed["executed"], false);
    assert_eq!(parsed["command"], HERDR_UNIX_INSTALL_COMMAND);

    // 3. --dry-run --json when already installed in ~/.local/bin/herdr (with empty PATH)
    //    MUST NOT spawn the binary (sentinel marker stays absent, version is null).
    let home2 = tempdir().unwrap();
    let empty_bin = home2.path().join("empty-bin");
    fs::create_dir_all(&empty_bin).unwrap();
    let sentinel = home2.path().join("herdr-was-executed.marker");
    let local_bin_dir = home2.path().join(".local/bin");
    fs::create_dir_all(&local_bin_dir).unwrap();
    let local_herdr = local_bin_dir.join("herdr");
    {
        use std::os::unix::fs::PermissionsExt;
        fs::write(
            &local_herdr,
            format!(
                "#!/bin/sh\necho ran > '{}'\necho 'herdr 0.9.5'\n",
                sentinel.display()
            ),
        )
        .unwrap();
        fs::set_permissions(&local_herdr, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let dry_installed = run_pdd_isolated(
        home2.path(),
        home2.path(),
        &empty_bin.to_string_lossy(),
        &["install", "herdr", "--dry-run", "--json"],
    );
    assert_eq!(dry_installed.code, 0, "stderr={}", dry_installed.stderr);
    assert_eq!(dry_installed.stderr, "");
    assert!(
        !sentinel.exists(),
        "--dry-run must NEVER spawn ~/.local/bin/herdr"
    );
    let parsed2: Value = serde_json::from_str(&dry_installed.stdout).unwrap();
    assert_eq!(parsed2["ok"], true);
    assert_eq!(parsed2["installed"], true);
    assert_eq!(parsed2["version"], Value::Null);
    assert_eq!(parsed2["path"], local_herdr.to_string_lossy().as_ref());
    assert_eq!(parsed2["executed"], false);
    assert_eq!(parsed2["command"], HERDR_UNIX_INSTALL_COMMAND);
}
