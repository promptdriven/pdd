#![cfg(unix)]

use pdd_setup::install::update::{check_cli_update, run_cli_update, CliUpdateOptions};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;

fn write_executable(path: &Path, contents: &str) {
    fs::write(path, contents).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

#[test]
fn managed_python_update_obeys_the_upgrade_and_setup_boundaries() {
    for (manager, store, store_var, args, hint) in [
        (
            "uv",
            "custom-tools",
            "UV_TOOL_DIR",
            "tool upgrade pdd-cli",
            "uv tool upgrade pdd-cli",
        ),
        (
            "pipx",
            "share/pipx/venvs",
            "PIPX_HOME",
            "upgrade pdd-cli",
            "pipx upgrade pdd-cli",
        ),
    ] {
        for (case, code, upgrade, setup) in [
            ("success", 0, true, true),
            ("dry-run", 0, false, false),
            ("missing", 1, false, false),
            ("failed", 1, true, false),
            ("setup-failed", 1, true, true),
            ("git", 1, false, false),
            ("unowned", 1, false, false),
        ] {
            let tmp = tempfile::tempdir().unwrap();
            let root = tmp.path().canonicalize().unwrap();
            let venv = root.join(store).join("pdd-cli");
            let package = venv.join("lib/python3.12/site-packages/pdd_cli");
            let native = package.join("_bin/pdd");
            let setup_entry = if manager == "pipx" {
                fs::create_dir_all(venv.join("bin")).unwrap();
                venv.join("bin/pdd")
            } else {
                native.clone()
            };
            let bin = root.join("bin");
            fs::create_dir_all(native.parent().unwrap()).unwrap();
            fs::create_dir(&bin).unwrap();
            if manager == "uv" {
                fs::write(venv.join("uv-receipt.toml"), "[tool]\n").unwrap();
            }
            if case == "git" {
                fs::create_dir(package.join(".git")).unwrap();
            }

            let log = root.join("calls");
            let replacement = root.join("replacement");
            let cache = root.join("release-check.json");
            fs::write(&cache, "cached").unwrap();
            write_executable(&native, "#!/bin/sh\nexit 99\n");
            write_executable(
                &replacement,
                &format!(
                    "#!/bin/sh\nprintf 'setup <%s> %s\\n' \"$*\" \"$PDD_NO_UPDATE_CHECK\" >> \"$CALLS\"\nexit {}\n",
                    if case == "setup-failed" { 7 } else { 0 }
                ),
            );
            if case != "missing" {
                write_executable(
                    &bin.join(manager),
                    &format!(
                        "#!/bin/sh\nprintf 'upgrade <%s> %s\\n' \"$*\" \"${{{store_var}}}\" >> \"$CALLS\"\n{}\n",
                        if case == "failed" {
                            "exit 7"
                        } else {
                            "/bin/mv \"$REPLACEMENT\" \"$SETUP_ENTRY\""
                        }
                    ),
                );
            }
            let env = BTreeMap::from([
                ("PATH".to_string(), bin.display().to_string()),
                ("HOME".to_string(), root.display().to_string()),
                ("PDD_STATE_DIR".to_string(), root.display().to_string()),
                ("PDD_LAUNCHER".to_string(), "pypi-native".to_string()),
                ("CALLS".to_string(), log.display().to_string()),
                ("SETUP_ENTRY".to_string(), setup_entry.display().to_string()),
                ("REPLACEMENT".to_string(), replacement.display().to_string()),
                (
                    store_var.to_string(),
                    root.join("other").display().to_string(),
                ),
            ]);
            let (mut out, mut err) = (Vec::new(), Vec::new());
            let update = if case == "dry-run" {
                check_cli_update
            } else {
                run_cli_update
            };
            let result = update(
                &CliUpdateOptions {
                    env: &env,
                    package_root: &package,
                    current_bin: None,
                    home: Some(&root),
                    cwd: &root,
                    state_home: None,
                    uid_override: Some(if case == "unowned" {
                        Some(pdd_infra::fs_safe::current_uid().wrapping_add(1))
                    } else {
                        None
                    }),
                    fetch_override: Some(&|_| panic!("unexpected GitHub lookup")),
                    spawn_override: None,
                    skip_host_warnings: true,
                    skip_delegated_setup: false,
                },
                &mut out,
                &mut err,
            );
            let err = String::from_utf8(err).unwrap();
            assert_eq!(result.exit_code, code, "{manager}/{case}: {err}");
            assert_eq!(cache.exists(), !setup, "{manager}/{case}: cache");
            if case == "dry-run" {
                assert_eq!(
                    String::from_utf8(out).unwrap(),
                    format!("Would run: {hint}\n")
                );
            }
            if setup {
                let store = root.join(store);
                let store = if manager == "pipx" {
                    store.parent().unwrap()
                } else {
                    &store
                };
                assert_eq!(
                    fs::read_to_string(&log).unwrap(),
                    format!(
                        "upgrade <{args}> {}\nsetup <setup --update> 1\n",
                        store.display()
                    ),
                    "{manager}/{case}"
                );
            } else if upgrade {
                let calls = fs::read_to_string(&log).unwrap();
                assert_eq!(calls.lines().count(), 1, "{manager}/{case}: {calls}");
                assert!(calls.starts_with(&format!("upgrade <{args}> ")), "{calls}");
            } else {
                assert!(!log.exists(), "{manager}/{case}: called a child");
            }
            if ["missing", "failed"].contains(&case) {
                assert!(err.contains(hint), "{manager}/{case}: {err}");
                assert!(
                    err.contains(if case == "missing" { "PATH" } else { "7" }),
                    "{err}"
                );
            }
            if case == "setup-failed" {
                assert!(err.contains("pdd setup --update"), "{err}");
            }
        }
    }
}
