// Prompt: prompts/cli/cli-update.prompt.md

use super::activation::{claim, record_attempt, version_matches};
use super::auto_update::{allowed, identify, stable_release, Channel};
use super::kind::classify_install_kind;
use super::managed::{npm, upgrade_python};
use super::native_release::{find_native_release_asset, replace_verified, trusted};
use crate::skills::BUNDLED_VERSION;
use crate::test_executable::write_executable;
use pdd_infra::fs_safe::current_uid;
use serde_json::json;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::io::Read;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::Mutex;

/// Serializes these update tests while native replacement writes and probes a binary.
static TEST_EXEC_LOCK: Mutex<()> = Mutex::new(());

fn write(path: &Path, bytes: impl AsRef<[u8]>) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, bytes).unwrap();
}
fn executable(path: &Path, bytes: impl AsRef<[u8]>) {
    write_executable(path, bytes, 0o751);
}

#[test]
fn all_terminal_and_environment_combinations() {
    for mask in 0..8 {
        let streams = [mask & 1 != 0, mask & 2 != 0, mask & 4 != 0];
        for key in [
            "CI",
            "Ci",
            "pdd_no_auto_update",
            "CONTINUOUS_INTEGRATION",
            "GITHUB_ACTIONS",
            "GITLAB_CI",
            "BUILDKITE",
            "TF_BUILD",
            "PDD_AGENT_SESSION",
            "PDD_AUTOPILOT_CONTEXT",
            "PDD_NO_UPDATE_CHECK",
            "PDD_NO_AUTO_UPDATE",
            "PDD_PATH_PROBE",
            "OTHER",
        ] {
            for value in ["", "0", "1", "true"] {
                let skip = match key {
                    "OTHER" => false,
                    "pdd_no_auto_update"
                    | "PDD_NO_AUTO_UPDATE"
                    | "PDD_NO_UPDATE_CHECK"
                    | "PDD_PATH_PROBE" => value == "1",
                    _ => true,
                };
                assert_eq!(
                    allowed(
                        &BTreeMap::from([(key.to_string(), value.to_string())]),
                        streams
                    ),
                    mask == 7 && !skip,
                    "{key}={value} {mask}"
                );
            }
        }
    }
}

#[test]
fn lock_checks_use_the_same_owner_as_install_classification() {
    let _guard = TEST_EXEC_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let bin = tmp.path().join("pdd");
    executable(&bin, b"\x7fELF");
    let install = classify_install_kind(tmp.path(), &BTreeMap::new(), None);
    let uid = Some(Some(12345));
    assert!(claim(&install, Some(&bin), uid, Some(&|_, _| 12345)).is_some());
    let foreign_lock = |path: &Path, _: &fs::Metadata| {
        if path.ends_with(".pdd-update.lock") {
            54321
        } else {
            12345
        }
    };
    assert!(claim(&install, Some(&bin), uid, Some(&foreign_lock)).is_none());
    assert!(claim(&install, Some(&bin), Some(None), None).is_some());
}

#[test]
fn claim_serializes_manual_and_background_attempts_and_rejects_unsafe_state() {
    if current_uid() == 0 {
        return;
    }
    let _guard = TEST_EXEC_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let bin = tmp.path().join("pdd");
    executable(&bin, b"\x7fELF");
    let install = classify_install_kind(tmp.path(), &BTreeMap::new(), None);
    let acquire = || claim(&install, Some(&bin), None, None);
    for (mode, safe) in [(0o4700, false), (0o2702, false), (0o2700, true)] {
        fs::set_permissions(tmp.path(), fs::Permissions::from_mode(mode)).unwrap();
        assert_eq!(acquire().is_some(), safe);
    }
    fs::set_permissions(&bin, fs::Permissions::from_mode(0o2751)).unwrap();
    assert!(acquire().is_none());
    fs::set_permissions(&bin, fs::Permissions::from_mode(0o751)).unwrap();
    let lock = acquire().unwrap();
    assert!(acquire().is_none());
    assert!(record_attempt(&lock, 100000).is_some());
    lock.unlock().unwrap();
    let held = acquire().unwrap();
    for elapsed in [0, 1, 86399] {
        assert!(record_attempt(&held, 100000 + elapsed).is_none())
    }
    assert!(record_attempt(&held, 186400).is_some());
    assert!(record_attempt(&held, 100000).is_some());
    held.unlock().unwrap();
    let state = tmp.path().join(".pdd-update.lock");
    write(&state, "bad timestamp");
    assert!(record_attempt(&acquire().unwrap(), 200000).is_none());
    fs::remove_file(&state).unwrap();
    symlink(&bin, &state).unwrap();
    assert!(acquire().is_none());
    assert_eq!(fs::read(&bin).unwrap(), b"\x7fELF");
}

#[test]
fn stable_release_never_uses_the_notice_prerelease_fallback() {
    let mut items = json!([
        {"tag_name":"v0.2.2"},{"tag_name":"0.2.3"},{"tag_name":"v0.2.5-rc.1"},
        {"tag_name":"v0.2.6","draft":true},{"tag_name":"v0.2.7","prerelease":true},
        {"tag_name":"alpha-v9.9.9"},{"tag_name":"v00.2.8"},{"tag_name":"v1.0.0-alpha+build"}
    ]);
    assert!(stable_release(items.clone(), "0.2.3").is_none());
    items
        .as_array_mut()
        .unwrap()
        .push(json!({"tag_name":"v0.2.4"}));
    assert_eq!(stable_release(items, "0.2.3").unwrap().0, "0.2.4");
    assert_eq!(
        stable_release(json!([{"tag_name":"v0.2.4+build.1"}]), "0.2.3")
            .unwrap()
            .0,
        "0.2.4+build.1"
    );
}

#[test]
fn rejects_untrusted_redirects_archives_wrong_platform_and_missing_digest() {
    for address in [
        "https://github.com.example.org/promptdriven/pdd/releases/download/v1/pdd",
        "https://github.com/other/pdd/releases/download/v1/pdd",
        "http://objects.githubusercontent.com/x",
        "https://github.com@other.example.org/x",
        "https://release-assets.githubusercontent.com:444/x",
        "https://github.com/promptdriven/pdd/releases/download/../../outside",
    ] {
        assert!(!trusted(&url::Url::parse(address).unwrap()));
    }
    assert!(trusted(
        &url::Url::parse("https://release-assets.githubusercontent.com/x").unwrap()
    ));
    for name in [
        "pdd-linux-x64.zip",
        "pdd-linux-x64.tar.gz",
        "pdd-linux-arm64",
        "pdd-linux-x64-wrapper",
        "pdd-linux-x64",
    ] {
        for digest in ["", "a", "zz", &"z".repeat(64), &"A".repeat(64)] {
            let release = json!({"tag_name":"v0.2.4","assets":[{"name":name,"digest":digest,"browser_download_url":format!("https://github.com/promptdriven/pdd/releases/download/v0.2.4/{name}")}]});
            assert_eq!(
                find_native_release_asset(&release, "linux", "x86_64")
                    .is_some_and(|a| a.is_direct_binary && a.sha256.is_some()),
                name == "pdd-linux-x64" && digest.starts_with('A')
            );
        }
    }
}

// Small native programs make the version probes exercise real process execution.
fn binary(root: &Path, version: &str) -> Vec<u8> {
    let path = root.join("fixture");
    write(
        &root.join("fixture.c"),
        format!("#include <stdio.h>\nint main(void){{puts(\"{version}\");return 0;}}"),
    );
    assert!(std::process::Command::new("cc")
        .current_dir(root)
        .args(["fixture.c", "-o", "fixture"])
        .status()
        .unwrap()
        .success());
    fs::read(path).unwrap()
}

fn version_matches_retrying_etxtbsy(path: &Path, expected: &str) -> bool {
    for attempt in 0..10 {
        if version_matches(path, expected) {
            return true;
        }
        let retry = match std::process::Command::new(path).arg("--version").output() {
            Ok(out) => {
                // Transient ETXTBSY already cleared between version_matches and this check;
                // retry only if the executable actually reports the expected version.
                out.status.success() && String::from_utf8_lossy(&out.stdout).trim() == expected
            }
            Err(err) => {
                err.kind() == std::io::ErrorKind::ExecutableFileBusy
                    || err.raw_os_error() == Some(rustix::io::Errno::TXTBSY.raw_os_error())
            }
        };
        if !retry || attempt == 9 {
            return false;
        }
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
    false
}

#[test]
fn verified_swap_preserves_permissions_and_open_handles_and_cleans_every_failure() {
    if current_uid() == 0 {
        return;
    }
    let _guard = TEST_EXEC_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let bin = root.join("bin/pdd");
    let old = binary(root, "0.2.3");
    let new = binary(root, "0.2.4");
    executable(&bin, &old);
    let digest = hex::encode_upper(Sha256::digest(&new));
    let unchanged = || {
        assert_eq!(fs::read(&bin).unwrap(), old);
        assert_eq!(fs::read_dir(bin.parent().unwrap()).unwrap().count(), 1);
    };
    for wrong in ["", &"f".repeat(64), &digest[1..]] {
        assert!(replace_verified(
            &bin,
            &new,
            wrong,
            "0.2.3",
            "0.2.4",
            version_matches_retrying_etxtbsy
        )
        .is_err());
        unchanged();
    }
    for invalid in [b"#!/bin/sh".as_slice(), b"\x7fELF", &new[..64]] {
        let sha = hex::encode(Sha256::digest(invalid));
        assert!(replace_verified(
            &bin,
            invalid,
            &sha,
            "0.2.3",
            "0.2.4",
            version_matches_retrying_etxtbsy
        )
        .is_err());
        unchanged();
    }
    for (current, next) in [("0.2.2", "0.2.4"), ("0.2.3", "0.2.5")] {
        assert!(replace_verified(
            &bin,
            &new,
            &digest,
            current,
            next,
            version_matches_retrying_etxtbsy
        )
        .is_err());
        unchanged();
    }
    assert!(
        replace_verified(&bin, &new, &digest, "0.2.3", "0.2.4", |path, _| {
            if path == bin {
                fs::set_permissions(path, fs::Permissions::from_mode(0o555)).unwrap();
            }
            true
        })
        .is_err()
    );
    unchanged();
    fs::set_permissions(&bin, fs::Permissions::from_mode(0o751)).unwrap();
    let mut open = fs::File::open(&bin).unwrap();
    replace_verified(
        &bin,
        &new,
        &digest,
        "0.2.3",
        "0.2.4",
        version_matches_retrying_etxtbsy,
    )
    .unwrap();
    let mut previous = vec![];
    open.read_to_end(&mut previous).unwrap();
    assert_eq!(previous, old);
    assert_eq!(fs::read(&bin).unwrap(), new);
    assert_eq!(
        fs::metadata(&bin).unwrap().permissions().mode() & 0o777,
        0o751
    );
    assert_eq!(fs::read_dir(bin.parent().unwrap()).unwrap().count(), 1);
}

#[test]
fn rejects_local_ephemeral_plain_pip_foreign_unwritable_and_ambiguous_installs() {
    let _guard = TEST_EXEC_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    for rel in [
        "project/node_modules/@promptdriven/pdd",
        "_npx/cache/node_modules/pdd",
        ".pnpm/store/pdd",
        "lib/python3.12/site-packages/pdd_cli",
        "checkout",
        "other",
    ] {
        let root = temp.path().join(rel);
        let bin = root.join("_bin/pdd");
        executable(&bin, b"\x7fELF");
        write(&temp.path().join("project/package.json"), "{}");
        fs::create_dir_all(temp.path().join("checkout/.git")).unwrap();
        let install = classify_install_kind(&root, &BTreeMap::new(), None);
        assert!(identify(&install, &bin, None).is_none(), "{rel}");
    }
    let bin = temp.path().join("pdd");
    executable(&bin, b"\x7fELF");
    let install = classify_install_kind(temp.path(), &BTreeMap::new(), None);
    fs::set_permissions(&bin, fs::Permissions::from_mode(0o555)).unwrap();
    assert!(identify(&install, &bin, Some(&bin)).is_none());
    let pkg = temp
        .path()
        .join("prefix/lib/node_modules/@promptdriven/pdd");
    fs::create_dir_all(&pkg).unwrap();
    let foreign = classify_install_kind(&pkg, &BTreeMap::new(), Some(Some(current_uid() + 1)));
    assert_eq!(foreign.kind, "unowned-prefix");
    assert!(identify(&foreign, &bin, None).is_none());
}

fn manager_env(root: &Path) -> BTreeMap<String, String> {
    BTreeMap::from([
        ("HOME".into(), root.display().to_string()),
        (
            "PATH".into(),
            format!("{}/bin:/usr/bin:/bin", root.display()),
        ),
    ])
}

fn package(root: &Path, version: &str, bytes: &[u8]) -> PathBuf {
    let os = if cfg!(target_os = "macos") {
        "darwin"
    } else {
        "linux"
    };
    let arch = if cfg!(target_arch = "aarch64") {
        "arm64"
    } else {
        "x64"
    };
    let native = root.join(format!("node_modules/@promptdriven/pdd-{os}-{arch}"));
    write(
        &root.join("package.json"),
        json!({"name":"@promptdriven/pdd","version":version}).to_string(),
    );
    write(&root.join("bin/pdd.mjs"), "");
    write(
        &native.join("package.json"),
        json!({"version":version}).to_string(),
    );
    let bin = native.join("bin/pdd");
    executable(&bin, bytes);
    bin
}

#[test]
fn npm_and_volta_install_only_matching_registry_native_packages_in_isolation() {
    if current_uid() == 0 {
        return;
    }
    let _guard = TEST_EXEC_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let env = manager_env(&root);
    let old = binary(&root, BUNDLED_VERSION);
    let new = binary(&root, "99.0.0");
    for (prefix, channel) in [("npm", Channel::Npm), ("volta", Channel::Volta)] {
        let prefix = root.join(prefix);
        let rel = if channel == Channel::Npm {
            "lib/node_modules/@promptdriven/pdd"
        } else {
            "tools/image/packages/@promptdriven/pdd/lib/node_modules/@promptdriven/pdd"
        };
        let live = prefix.join(rel);
        let bin = package(&live, BUNDLED_VERSION, &old);
        let install = classify_install_kind(&live, &env, None);
        assert_eq!(identify(&install, &bin, None), Some(channel));
        assert!(upgrade_python(&install, &bin, &env, |_| panic!("wrong source")).is_none());
        let manager = if channel == Channel::Npm {
            root.join("bin/npm")
        } else {
            write(&prefix.join("tools/user/platform.json"), "{}");
            write(&prefix.join("tools/image/node/22/bin/node"), "node");
            write(&prefix.join("tools/inventory/node/node-v22-npm"), "10");
            write(&prefix.join("tools/image/npm/10/bin/npm"), "npm");
            prefix.join("bin/npm")
        };
        for (registry, staged, ok) in [
            ("98.0.0", "99.0.0", false),
            ("99.0.0", "98.0.0", false),
            ("99.0.0", "99.0.0", true),
        ] {
            package(&root.join("candidate"), staged, &new);
            executable(
                &manager,
                format!(
                    r#"#!/bin/sh
set -eu
if [ -n "${{VOLTA_HOME:-}}" ]; then
  test -f "$VOLTA_HOME/tools/user/platform.json"
  test -f "$VOLTA_HOME/tools/image/node/22/bin/node"
  test "$(cat "$VOLTA_HOME/tools/inventory/node/node-v22-npm")" = 10
  test -f "$VOLTA_HOME/tools/image/npm/10/bin/npm"
  if [ "$1" = view ]; then test "$VOLTA_HOME" = "$HOME/volta"; fi
fi
if [ "$1" = view ]; then echo '"{registry}"'; exit 0; fi
case "$*" in "install -g "*"--include=optional @promptdriven/pdd@99.0.0") ;; *) exit 1;; esac
if [ -n "${{VOLTA_HOME:-}}" ]; then
  case "$*" in *--prefix*) exit 1;; esac
  target="$VOLTA_HOME"
else
  test "$3" = --prefix
  target="$4"
fi
test "$target" = "$PWD"
mkdir -p "$target/{rel}"
cp -R "$HOME/candidate/." "$target/{rel}"
"#
                ),
            );
            assert_eq!(npm(&install, &bin, &env, "99.0.0").is_some(), ok);
            assert_eq!(&fs::read(&bin).unwrap(), if ok { &new } else { &old });
        }
    }
}

#[test]
fn python_managers_upgrade_copies_and_failed_installs_leave_live_environment_unchanged() {
    if current_uid() == 0 {
        return;
    }
    let _guard = TEST_EXEC_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let env = manager_env(&root);
    let old = binary(&root, BUNDLED_VERSION);
    let new = binary(&root, "99.0.0");
    executable(&root.join("candidate"), &new);
    for (tool, rel, args, store, channel) in [
        (
            "uv",
            "uv/pdd-cli",
            "tool upgrade pdd-cli",
            "$UV_TOOL_DIR/pdd-cli",
            Channel::Uv,
        ),
        (
            "pipx",
            "pipx/venvs/pdd-cli",
            "upgrade pdd-cli",
            "$PIPX_HOME/venvs/pdd-cli",
            Channel::Pipx,
        ),
    ] {
        let live = root.join(rel);
        let package = live.join("lib/python3.12/site-packages/pdd_cli");
        let bin = package.join("_bin/pdd");
        executable(&bin, &old);
        executable(
            &live.join("bin/pdd"),
            format!("#!{}/bin/python\n", live.display()),
        );
        if tool == "uv" {
            write(
                &live.join("uv-receipt.toml"),
                "[tool]\nentrypoints = [{name = \"pdd\", install-path = \"/example/bin/pdd\"}]",
            );
        }
        let shared = root.join("pipx/shared/lib/python3.12/site-packages");
        let pth = package.parent().unwrap().join("pipx_shared.pth");
        if tool == "pipx" {
            write(&shared.join("pip/__init__.py"), "original");
            write(&pth, format!("{}\n", shared.display()));
            write(
                &live.join("pipx_metadata.json"),
                json!({"main_package":{"package_or_url":"pdd-cli","pip_args":[]}}).to_string(),
            );
        }
        let install = classify_install_kind(&package, &env, None);
        assert_eq!(identify(&install, &bin, None), Some(channel));
        assert!(npm(&install, &bin, &env, "99.0.0").is_none());
        for code in [1, 0] {
            executable(
                &root.join("bin").join(tool),
                format!(
                    r#"#!/bin/sh
set -eu
if [ "{tool}" = uv ]; then
    test "$*" = "{args} --no-index --find-links $PWD"
    grep -Fx 'entrypoints = []' "{store}/uv-receipt.toml"
else
    test "$*" = "{args}"
    test "$PIPX_HOME" = "$PWD"
    shared="$PIPX_HOME/shared/lib/python3.12/site-packages"
    grep -Fx "$shared" "{store}/lib/python3.12/site-packages/pipx_shared.pth"
    grep -Fx original "$shared/pip/__init__.py"
    echo changed > "$shared/pip/__init__.py"
fi
test "$PIP_NO_INDEX$UV_NO_INDEX$UV_OFFLINE$UV_NO_CACHE" = 1111
site="{store}/lib/python3.12/site-packages"
# Replace the inode so a fork during the original environment copy cannot block exec.
cp "$HOME/candidate" "$site/pdd_cli/_bin/pdd.new"
mv "$site/pdd_cli/_bin/pdd.new" "$site/pdd_cli/_bin/pdd"
mkdir -p "$site/pdd_cli-99.0.0.dist-info"
touch "$site/pdd_cli-99.0.0.dist-info/METADATA"
exit {code}
"#
                ),
            );
            assert_eq!(
                upgrade_python(&install, &bin, &env, |_| Some("99.0.0".into())).is_some(),
                code == 0
            );
            assert_eq!(
                &fs::read(&bin).unwrap(),
                if code == 0 { &new } else { &old }
            );
            if tool == "pipx" {
                assert_eq!(
                    fs::read_to_string(&pth).unwrap(),
                    format!("{}\n", shared.display())
                );
                assert_eq!(
                    fs::read_to_string(shared.join("pip/__init__.py")).unwrap(),
                    "original"
                );
            }
            assert_eq!(
                fs::read_to_string(live.join("bin/pdd")).unwrap(),
                format!("#!{}/bin/python\n", live.display())
            );
        }
    }
}
