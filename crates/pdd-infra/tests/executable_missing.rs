//! Regression tests for `executable_missing` executable discovery.
//!
//! The expected behavior mirrors what Rust's `std::process::Command` does on
//! each host. On Windows: `PATH` splits on `;`, empty entries are ignored,
//! `.exe` is appended to extensionless names, `PATHEXT` is not modeled, and a
//! missing `PATH` is uncertain. On Unix: an empty `PATH` entry means the
//! current directory and a missing `PATH` falls back to the POSIX default.

use pdd_infra::subprocess::executable_missing;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

const TOOL: &str = "pddtesttool";

fn env(pairs: &[(&str, &str)]) -> BTreeMap<String, String> {
    pairs
        .iter()
        .map(|(key, value)| (key.to_string(), value.to_string()))
        .collect()
}

fn touch(path: &Path) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, b"pdd test fixture").unwrap();
}

fn path_list(entries: &[&Path]) -> String {
    entries
        .iter()
        .map(|entry| entry.to_str().unwrap())
        .collect::<Vec<_>>()
        .join(if cfg!(windows) { ";" } else { ":" })
}

#[test]
fn missing_cwd_is_not_reported_missing() {
    let tmp = tempfile::tempdir().unwrap();
    let absent = tmp.path().join("absent");
    assert!(!executable_missing(TOOL, &absent, &env(&[])));
}

#[test]
fn cwd_that_is_a_file_is_not_reported_missing() {
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("file");
    touch(&file);
    assert!(!executable_missing(TOOL, &file, &env(&[])));
}

#[test]
fn command_present_on_path_is_not_missing() {
    let tmp = tempfile::tempdir().unwrap();
    let bin = tmp.path().join("bin");
    // Windows bare-name search probes only `<name>.exe` when the name has no
    // dot (an exact extensionless file is not resolved); Unix execvp tries the
    // exact name.
    let installed = if cfg!(windows) {
        format!("{TOOL}.exe")
    } else {
        TOOL.to_string()
    };
    touch(&bin.join(installed));
    assert!(!executable_missing(
        TOOL,
        tmp.path(),
        &env(&[("PATH", &path_list(&[bin.as_path()]))])
    ));
}

#[test]
fn command_absent_from_path_is_missing() {
    let tmp = tempfile::tempdir().unwrap();
    let bin = tmp.path().join("bin");
    fs::create_dir_all(&bin).unwrap();
    assert!(executable_missing(
        TOOL,
        tmp.path(),
        &env(&[("PATH", &path_list(&[bin.as_path()]))])
    ));
}

#[test]
fn qualified_command_is_resolved_against_cwd() {
    let tmp = tempfile::tempdir().unwrap();
    touch(&tmp.path().join("sub").join(format!("{TOOL}.exe")));
    assert!(!executable_missing(
        &format!("./sub/{TOOL}.exe"),
        tmp.path(),
        &env(&[])
    ));
    assert!(executable_missing(
        "./sub/absent.exe",
        tmp.path(),
        &env(&[])
    ));
}

#[cfg(unix)]
#[test]
fn unix_empty_path_entry_means_cwd() {
    let tmp = tempfile::tempdir().unwrap();
    touch(&tmp.path().join(TOOL));
    for path in ["/nonexistent-a::/nonexistent-b", ""] {
        assert!(
            !executable_missing(TOOL, tmp.path(), &env(&[("PATH", path)])),
            "PATH={path:?}"
        );
    }
}

#[cfg(unix)]
#[test]
fn unix_missing_path_uses_posix_default() {
    let tmp = tempfile::tempdir().unwrap();
    assert!(executable_missing(
        "pdd-eng001-no-such-tool",
        tmp.path(),
        &env(&[])
    ));
}

#[cfg(unix)]
#[test]
fn unix_backslash_is_not_a_path_separator() {
    let tmp = tempfile::tempdir().unwrap();
    touch(&tmp.path().join("sub").join(TOOL));
    let bin = tmp.path().join("bin");
    fs::create_dir_all(&bin).unwrap();
    assert!(executable_missing(
        &format!("sub\\{TOOL}"),
        tmp.path(),
        &env(&[("PATH", &path_list(&[bin.as_path()]))])
    ));
}

#[cfg(unix)]
#[test]
fn unix_broken_symlink_counts_as_present() {
    use std::os::unix::fs::symlink;
    let tmp = tempfile::tempdir().unwrap();
    let bin = tmp.path().join("bin");
    fs::create_dir_all(&bin).unwrap();
    symlink(bin.join("nowhere"), bin.join(TOOL)).unwrap();
    assert!(!executable_missing(
        TOOL,
        tmp.path(),
        &env(&[("PATH", &path_list(&[bin.as_path()]))])
    ));
}

#[cfg(windows)]
#[test]
fn windows_bare_name_finds_exe_candidate() {
    let tmp = tempfile::tempdir().unwrap();
    let bin = tmp.path().join("bin");
    touch(&bin.join(format!("{TOOL}.exe")));
    assert!(!executable_missing(
        TOOL,
        tmp.path(),
        &env(&[("PATH", &path_list(&[bin.as_path()]))])
    ));
}

#[cfg(windows)]
#[test]
fn windows_bare_name_does_not_model_pathext() {
    let tmp = tempfile::tempdir().unwrap();
    let bin = tmp.path().join("bin");
    touch(&bin.join(format!("{TOOL}.cmd")));
    assert!(executable_missing(
        TOOL,
        tmp.path(),
        &env(&[("PATH", &path_list(&[bin.as_path()]))])
    ));
}

#[cfg(windows)]
#[test]
fn windows_missing_command_on_absolute_path_is_missing() {
    let tmp = tempfile::tempdir().unwrap();
    let empty = tmp.path().join("empty");
    fs::create_dir_all(&empty).unwrap();
    assert!(executable_missing(
        TOOL,
        tmp.path(),
        &env(&[("PATH", &path_list(&[empty.as_path()]))])
    ));
}

#[cfg(windows)]
#[test]
fn windows_semicolon_separates_path_entries() {
    let tmp = tempfile::tempdir().unwrap();
    let empty_a = tmp.path().join("empty-a");
    let bin = tmp.path().join("bin");
    let empty_b = tmp.path().join("empty-b");
    fs::create_dir_all(&empty_a).unwrap();
    fs::create_dir_all(&empty_b).unwrap();
    touch(&bin.join(format!("{TOOL}.exe")));
    assert!(!executable_missing(
        TOOL,
        tmp.path(),
        &env(&[(
            "PATH",
            &path_list(&[empty_a.as_path(), bin.as_path(), empty_b.as_path()])
        )])
    ));
}

#[cfg(windows)]
#[test]
fn windows_path_key_is_case_insensitive() {
    let tmp = tempfile::tempdir().unwrap();
    let bin = tmp.path().join("bin");
    touch(&bin.join(format!("{TOOL}.exe")));
    assert!(!executable_missing(
        TOOL,
        tmp.path(),
        &env(&[("Path", &path_list(&[bin.as_path()]))])
    ));
}

#[cfg(windows)]
#[test]
fn windows_path_key_is_matched_case_insensitively() {
    let tmp = tempfile::tempdir().unwrap();
    let empty = tmp.path().join("empty");
    fs::create_dir_all(&empty).unwrap();
    assert!(executable_missing(
        TOOL,
        tmp.path(),
        &env(&[("Path", &path_list(&[empty.as_path()]))])
    ));
}

#[cfg(windows)]
#[test]
fn windows_missing_path_key_is_conservative() {
    let tmp = tempfile::tempdir().unwrap();
    assert!(!executable_missing(TOOL, tmp.path(), &env(&[])));
}

#[cfg(windows)]
#[test]
fn windows_empty_path_entries_are_filtered_not_cwd() {
    let tmp = tempfile::tempdir().unwrap();
    touch(&tmp.path().join(TOOL));
    touch(&tmp.path().join(format!("{TOOL}.exe")));
    for path in ["", ";", ";;"] {
        assert!(
            executable_missing(TOOL, tmp.path(), &env(&[("PATH", path)])),
            "PATH={path:?}"
        );
    }
}

#[cfg(windows)]
#[test]
fn windows_relative_path_entry_is_conservative() {
    let tmp = tempfile::tempdir().unwrap();
    assert!(!executable_missing(
        TOOL,
        tmp.path(),
        &env(&[("PATH", "pdd-no-such-relative-dir")])
    ));
}

#[cfg(windows)]
#[test]
fn windows_duplicate_path_keys_are_conservative() {
    let tmp = tempfile::tempdir().unwrap();
    let empty = tmp.path().join("empty");
    let bin = tmp.path().join("bin");
    fs::create_dir_all(&empty).unwrap();
    touch(&bin.join(format!("{TOOL}.exe")));
    assert!(!executable_missing(
        TOOL,
        tmp.path(),
        &env(&[
            ("PATH", &path_list(&[empty.as_path()])),
            ("Path", &path_list(&[bin.as_path()])),
        ])
    ));
}

#[cfg(windows)]
#[test]
fn windows_backslash_is_a_qualified_separator() {
    let tmp = tempfile::tempdir().unwrap();
    touch(&tmp.path().join("sub").join(format!("{TOOL}.exe")));
    let empty = tmp.path().join("empty");
    fs::create_dir_all(&empty).unwrap();
    assert!(!executable_missing(
        &format!("sub\\{TOOL}.exe"),
        tmp.path(),
        &env(&[("PATH", &path_list(&[empty.as_path()]))])
    ));
}

#[cfg(windows)]
#[test]
fn windows_extensionless_qualified_path_probes_exe() {
    let tmp = tempfile::tempdir().unwrap();
    touch(&tmp.path().join("sub").join(format!("{TOOL}.exe")));
    assert!(!executable_missing(
        &format!("sub\\{TOOL}"),
        tmp.path(),
        &env(&[])
    ));
}

#[cfg(windows)]
#[test]
fn windows_drive_relative_path_is_conservative() {
    let tmp = tempfile::tempdir().unwrap();
    let drive = tmp.path().to_string_lossy().chars().next().unwrap();
    let command = format!("{drive}:{TOOL}");
    let empty = tmp.path().join("empty");
    fs::create_dir_all(&empty).unwrap();
    assert!(!executable_missing(
        &command,
        tmp.path(),
        &env(&[("PATH", &path_list(&[empty.as_path()]))])
    ));
}

#[cfg(windows)]
#[test]
fn windows_metadata_existence_is_not_executability() {
    let tmp = tempfile::tempdir().unwrap();
    let bin = tmp.path().join("bin");
    fs::create_dir_all(bin.join(format!("{TOOL}.exe"))).unwrap();
    assert!(!executable_missing(
        TOOL,
        tmp.path(),
        &env(&[("PATH", &path_list(&[bin.as_path()]))])
    ));
}

#[cfg(windows)]
#[test]
fn windows_quoted_path_entry_is_unquoted() {
    let tmp = tempfile::tempdir().unwrap();
    let bin = tmp.path().join("bin");
    touch(&bin.join(format!("{TOOL}.exe")));
    let quoted = format!("\"{}\"", bin.to_str().unwrap());
    assert!(!executable_missing(
        TOOL,
        tmp.path(),
        &env(&[("PATH", &quoted)])
    ));
}

#[cfg(windows)]
#[test]
fn windows_extensioned_bare_name_is_not_double_probed() {
    let tmp = tempfile::tempdir().unwrap();
    let bin = tmp.path().join("bin");
    touch(&bin.join(format!("{TOOL}.cmd.exe")));
    assert!(executable_missing(
        &format!("{TOOL}.cmd"),
        tmp.path(),
        &env(&[("PATH", &path_list(&[bin.as_path()]))])
    ));
}

// --- Assignment 009 corrections -------------------------------------------------

/// Run one helper test of this same binary in a child process with `parent_cwd`
/// as its working directory. Never changes this process's cwd.
#[cfg(windows)]
fn windows_probe(
    test_name: &str,
    parent_cwd: &Path,
    envs: &[(&str, &str)],
) -> std::process::Output {
    let mut cmd = std::process::Command::new(std::env::current_exe().unwrap());
    cmd.args(["--exact", test_name, "--test-threads=1", "--quiet"])
        .current_dir(parent_cwd)
        .stdin(std::process::Stdio::null());
    for (key, value) in envs {
        cmd.env(key, value);
    }
    cmd.output().unwrap()
}

#[cfg(windows)]
fn assert_helper_ok(out: &std::process::Output) {
    assert!(
        out.status.success(),
        "helper failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// Child-process half of `windows_relative_qualified_*`: the process cwd is the
/// "parent" directory chosen by the parent test, `PDD_EM_REL_CHILD_CWD` is the
/// `current_dir` passed to `Command`.
#[cfg(windows)]
#[test]
fn helper_windows_relative_qualified_probe() {
    let Ok(child_cwd) = std::env::var("PDD_EM_REL_CHILD_CWD") else {
        return;
    };
    let child_cwd = std::path::PathBuf::from(child_cwd);
    let command = std::env::var("PDD_EM_REL_COMMAND").unwrap();
    let expect_spawn_ok = std::env::var("PDD_EM_REL_EXPECT_SPAWN_OK").unwrap() == "1";
    let expect_missing = std::env::var("PDD_EM_REL_EXPECT_MISSING").unwrap() == "1";
    let empty_bin = std::env::var("PDD_EM_REL_EMPTY_BIN").unwrap();

    let spawn = std::process::Command::new(&command)
        .arg("--list")
        .current_dir(&child_cwd)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn();
    assert_eq!(
        spawn.is_ok(),
        expect_spawn_ok,
        "std spawn for {command:?}: {:?}",
        spawn.as_ref().err()
    );
    if let Ok(mut child) = spawn {
        let _ = child.wait();
    }
    let env: BTreeMap<String, String> = [("PATH".to_string(), empty_bin)].into();
    assert_eq!(
        executable_missing(&command, &child_cwd, &env),
        expect_missing,
        "classifier for {command:?}"
    );
}

/// A relative qualified program is resolved by Rust against the parent process
/// cwd, not `Command::current_dir`. The supplied cwd must not hide that.
#[cfg(windows)]
#[test]
fn windows_relative_qualified_resolves_against_parent_cwd() {
    let tmp = tempfile::tempdir().unwrap();
    let parent = tmp.path().join("parent");
    let child = tmp.path().join("child");
    let empty_bin = tmp.path().join("empty-bin");
    fs::create_dir_all(parent.join("sub")).unwrap();
    fs::create_dir_all(&child).unwrap();
    fs::create_dir_all(&empty_bin).unwrap();
    let exe = std::env::current_exe().unwrap();
    fs::copy(&exe, parent.join("sub").join("rel-tool.exe")).unwrap();
    let out = windows_probe(
        "helper_windows_relative_qualified_probe",
        &parent,
        &[
            ("PDD_EM_REL_CHILD_CWD", child.to_str().unwrap()),
            ("PDD_EM_REL_COMMAND", "sub\\rel-tool.exe"),
            ("PDD_EM_REL_EXPECT_SPAWN_OK", "1"),
            ("PDD_EM_REL_EXPECT_MISSING", "0"),
            ("PDD_EM_REL_EMPTY_BIN", empty_bin.to_str().unwrap()),
        ],
    );
    assert_helper_ok(&out);
}

/// The supplied cwd is still checked as a conservative superset: a program that
/// only exists there cannot spawn, but is reported as "not definitely missing".
#[cfg(windows)]
#[test]
fn windows_relative_qualified_only_in_child_cwd_is_conservative() {
    let tmp = tempfile::tempdir().unwrap();
    let parent = tmp.path().join("parent");
    let child = tmp.path().join("child");
    let empty_bin = tmp.path().join("empty-bin");
    fs::create_dir_all(&parent).unwrap();
    fs::create_dir_all(child.join("sub")).unwrap();
    fs::create_dir_all(&empty_bin).unwrap();
    let exe = std::env::current_exe().unwrap();
    fs::copy(&exe, child.join("sub").join("child-only.exe")).unwrap();
    let out = windows_probe(
        "helper_windows_relative_qualified_probe",
        &parent,
        &[
            ("PDD_EM_REL_CHILD_CWD", child.to_str().unwrap()),
            ("PDD_EM_REL_COMMAND", "sub\\child-only.exe"),
            ("PDD_EM_REL_EXPECT_SPAWN_OK", "0"),
            ("PDD_EM_REL_EXPECT_MISSING", "0"),
            ("PDD_EM_REL_EMPTY_BIN", empty_bin.to_str().unwrap()),
        ],
    );
    assert_helper_ok(&out);
}

/// Absent from both the supplied cwd and the parent cwd: a definite miss.
#[cfg(windows)]
#[test]
fn windows_relative_qualified_absent_everywhere_is_missing() {
    let tmp = tempfile::tempdir().unwrap();
    let parent = tmp.path().join("parent");
    let child = tmp.path().join("child");
    let empty_bin = tmp.path().join("empty-bin");
    fs::create_dir_all(&parent).unwrap();
    fs::create_dir_all(&child).unwrap();
    fs::create_dir_all(&empty_bin).unwrap();
    let out = windows_probe(
        "helper_windows_relative_qualified_probe",
        &parent,
        &[
            ("PDD_EM_REL_CHILD_CWD", child.to_str().unwrap()),
            ("PDD_EM_REL_COMMAND", "sub\\absent-eng001.exe"),
            ("PDD_EM_REL_EXPECT_SPAWN_OK", "0"),
            ("PDD_EM_REL_EXPECT_MISSING", "1"),
            ("PDD_EM_REL_EMPTY_BIN", empty_bin.to_str().unwrap()),
        ],
    );
    assert_helper_ok(&out);
}

/// `std` appends `.exe` to a qualified path unless it already ends with `.exe`,
/// even when another extension is present: probed `sub\weird.cmd` resolves
/// `sub\weird.cmd.exe`. Bare names differ: `weird.cmd` probes only
/// `weird.cmd`, never `weird.cmd.exe`.
#[cfg(windows)]
#[test]
fn windows_qualified_appends_exe_for_other_extension() {
    let tmp = tempfile::tempdir().unwrap();
    let sub = tmp.path().join("sub");
    touch(&sub.join(format!("{TOOL}.cmd.exe")));
    assert!(!executable_missing(
        &format!("sub\\{TOOL}.cmd"),
        tmp.path(),
        &env(&[])
    ));
    assert!(executable_missing(
        &format!("{TOOL}.cmd"),
        tmp.path(),
        &env(&[("PATH", &path_list(&[sub.as_path()]))])
    ));
}

/// A qualified path is probed with `.exe` appended to the raw name, so
/// `sub\tool.` resolves `sub\tool..exe`. The bare name `tool.` probes only
/// `tool.` itself.
#[cfg(windows)]
#[test]
fn windows_qualified_appends_exe_after_trailing_dot() {
    let tmp = tempfile::tempdir().unwrap();
    let sub = tmp.path().join("sub");
    touch(&sub.join(format!("{TOOL}..exe")));
    assert!(!executable_missing(
        &format!("sub\\{TOOL}."),
        tmp.path(),
        &env(&[])
    ));
    assert!(executable_missing(
        &format!("{TOOL}."),
        tmp.path(),
        &env(&[("PATH", &path_list(&[sub.as_path()]))])
    ));
}

/// An extensionless bare name is never resolved as-is: `std` probes only
/// `<name>.exe`. Probed with real `Command`: a file named exactly `noext`
/// gives NotFound.
#[cfg(windows)]
#[test]
fn windows_bare_name_without_extension_does_not_resolve_exact_file() {
    let tmp = tempfile::tempdir().unwrap();
    let bin = tmp.path().join("bin");
    touch(&bin.join(TOOL));
    assert!(executable_missing(
        TOOL,
        tmp.path(),
        &env(&[("PATH", &path_list(&[bin.as_path()]))])
    ));
}

/// A bare name containing a dot probes that exact name, so a `.cmd`-only
/// candidate is resolved for `tool.cmd` but not for `tool`.
#[cfg(windows)]
#[test]
fn windows_bare_name_with_dot_probes_exact_name_only() {
    let tmp = tempfile::tempdir().unwrap();
    let bin = tmp.path().join("bin");
    touch(&bin.join(format!("{TOOL}.cmd")));
    let path = env(&[("PATH", &path_list(&[bin.as_path()]))]);
    assert!(executable_missing(TOOL, tmp.path(), &path));
    assert!(!executable_missing(
        &format!("{TOOL}.cmd"),
        tmp.path(),
        &path
    ));
}

/// A trailing separator is rejected by `std` with InvalidInput, not ENOENT.
#[cfg(windows)]
#[test]
fn windows_trailing_separator_is_conservative() {
    let tmp = tempfile::tempdir().unwrap();
    assert!(!executable_missing(
        "pdd-no-such-dir\\",
        tmp.path(),
        &env(&[])
    ));
}

/// `std` resolves the child PATH first, but still searches the current-exe
/// directory, the system/Windows directories and the parent PATH afterwards.
/// This helper runs with a parent PATH that contains nothing.
#[cfg(windows)]
#[test]
fn helper_windows_system_directory_probe() {
    let Ok(empty_bin) = std::env::var("PDD_EM_SYS_EMPTY_BIN") else {
        return;
    };
    let spawn = std::process::Command::new("cmd")
        .args(["/c", "exit 0"])
        .env_clear()
        .env("PATH", &empty_bin)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn();
    assert!(
        spawn.is_ok(),
        "cmd must resolve through the system directory: {:?}",
        spawn.as_ref().err()
    );
    if let Ok(mut child) = spawn {
        let _ = child.wait();
    }
    let env: BTreeMap<String, String> = [("PATH".to_string(), empty_bin)].into();
    assert!(!executable_missing(
        "cmd",
        &std::env::current_dir().unwrap(),
        &env
    ));
}

#[cfg(windows)]
#[test]
fn windows_system_directory_is_searched() {
    let tmp = tempfile::tempdir().unwrap();
    let empty_bin = tmp.path().join("empty-bin");
    fs::create_dir_all(&empty_bin).unwrap();
    let out = windows_probe(
        "helper_windows_system_directory_probe",
        tmp.path(),
        &[("PDD_EM_SYS_EMPTY_BIN", empty_bin.to_str().unwrap())],
    );
    assert_helper_ok(&out);
}

/// Child PATH is empty and the tool lives only on the parent PATH, which
/// `Command` searches last.
#[cfg(windows)]
#[test]
fn helper_windows_parent_path_probe() {
    let Ok(empty_bin) = std::env::var("PDD_EM_PARENT_EMPTY_BIN") else {
        return;
    };
    let spawn = std::process::Command::new("parent-path-tool")
        .arg("--list")
        .env_clear()
        .env("PATH", &empty_bin)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn();
    assert!(
        spawn.is_ok(),
        "the parent PATH must be searched: {:?}",
        spawn.as_ref().err()
    );
    if let Ok(mut child) = spawn {
        let _ = child.wait();
    }
    let env: BTreeMap<String, String> = [("PATH".to_string(), empty_bin)].into();
    assert!(!executable_missing(
        "parent-path-tool",
        &std::env::current_dir().unwrap(),
        &env
    ));
}

#[cfg(windows)]
#[test]
fn windows_parent_path_is_searched() {
    let tmp = tempfile::tempdir().unwrap();
    let tool_dir = tmp.path().join("parent-bin");
    let empty_bin = tmp.path().join("empty-bin");
    fs::create_dir_all(&tool_dir).unwrap();
    fs::create_dir_all(&empty_bin).unwrap();
    let exe = std::env::current_exe().unwrap();
    fs::copy(&exe, tool_dir.join("parent-path-tool.exe")).unwrap();
    let out = windows_probe(
        "helper_windows_parent_path_probe",
        tmp.path(),
        &[
            ("PDD_EM_PARENT_EMPTY_BIN", empty_bin.to_str().unwrap()),
            ("PATH", tool_dir.to_str().unwrap()),
        ],
    );
    assert_helper_ok(&out);
}

/// The directory of the running executable is searched before PATH.
#[cfg(windows)]
#[test]
fn windows_application_directory_is_searched() {
    let tmp = tempfile::tempdir().unwrap();
    let empty_bin = tmp.path().join("empty-bin");
    fs::create_dir_all(&empty_bin).unwrap();
    let exe_name = std::env::current_exe()
        .unwrap()
        .file_name()
        .unwrap()
        .to_owned();
    let spawn = std::process::Command::new(&exe_name)
        .arg("--list")
        .env_clear()
        .env("PATH", &empty_bin)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn();
    assert!(
        spawn.is_ok(),
        "the current-exe directory must be searched: {:?}",
        spawn.as_ref().err()
    );
    if let Ok(mut child) = spawn {
        let _ = child.wait();
    }
    assert!(!executable_missing(
        exe_name.to_str().unwrap(),
        tmp.path(),
        &env(&[("PATH", empty_bin.to_str().unwrap())])
    ));
}

/// UNC entries may be an unavailable network share; `ERROR_BAD_NETPATH` maps
/// to `NotFound`, so probing cannot prove absence. Loopback keeps a regression
/// bounded to this machine instead of a remote share.
#[cfg(windows)]
#[test]
fn windows_unc_path_entry_is_uncertain() {
    let tmp = tempfile::tempdir().unwrap();
    let unc = r"\\127.0.0.1\pdd-eng001-no-such-share\bin";
    assert!(!executable_missing(
        TOOL,
        tmp.path(),
        &env(&[("PATH", unc)])
    ));
}

#[cfg(windows)]
#[test]
fn windows_unc_qualified_command_is_uncertain() {
    let tmp = tempfile::tempdir().unwrap();
    let unc = r"\\127.0.0.1\pdd-eng001-no-such-share\tool.exe";
    assert!(!executable_missing(unc, tmp.path(), &env(&[])));
}

/// A verbatim local disk path is not a network path and is probed normally.
#[cfg(windows)]
#[test]
fn windows_verbatim_disk_path_is_probed() {
    let tmp = tempfile::tempdir().unwrap();
    touch(&tmp.path().join("sub").join(format!("{TOOL}.exe")));
    let verbatim = format!(r"\\?\{}\sub\{TOOL}.exe", tmp.path().display());
    assert!(!executable_missing(&verbatim, tmp.path(), &env(&[])));
}
