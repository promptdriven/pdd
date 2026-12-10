#![cfg(unix)]

use pdd_setup::install::kind::classify_install_kind;
use pdd_setup::install::update::{check_cli_update, run_cli_update, CliUpdateOptions};
use std::collections::BTreeMap;
use std::fs;
use std::io::ErrorKind;
use std::os::unix::fs::{symlink, MetadataExt};
use std::path::{Path, PathBuf};
use std::sync::Mutex;

static ROOT_PREFIX_LOCK: Mutex<()> = Mutex::new(());

struct RootOwnedNpmFixture {
    package_root: PathBuf,
    created_files: Vec<PathBuf>,
    created_dirs: Vec<PathBuf>,
}

impl RootOwnedNpmFixture {
    fn create(package_name: &str) -> Option<Self> {
        let base = ["/tmp", "/var/tmp"].into_iter().find_map(|candidate| {
            let real = fs::canonicalize(candidate).ok()?;
            let meta = fs::metadata(&real).ok()?;
            (meta.is_dir() && meta.uid() == 0).then_some(real)
        })?;

        let mut created_dirs = Vec::new();
        let mut created_files = Vec::new();
        let mut current = base;
        let parts: Vec<&str> = std::iter::once("node_modules")
            .chain(package_name.split('/'))
            .collect();
        for part in parts {
            current = current.join(part);
            match fs::create_dir(&current) {
                Ok(()) => created_dirs.push(current.clone()),
                Err(err) if err.kind() == ErrorKind::AlreadyExists => {}
                Err(_) => return None,
            }
        }

        let pkg_json = current.join("package.json");
        if !pkg_json.exists() {
            fs::write(
                &pkg_json,
                format!(
                    "{{\"name\":\"{package_name}\",\"version\":\"0.1.68\",\"bin\":{{\"pdd\":\"bin/pdd.mjs\"}}}}\n"
                ),
            )
            .ok()?;
            created_files.push(pkg_json);
        }

        Some(Self {
            package_root: current,
            created_files,
            created_dirs,
        })
    }
}

impl Drop for RootOwnedNpmFixture {
    fn drop(&mut self) {
        for file in self.created_files.iter().rev() {
            let _ = fs::remove_file(file);
        }
        for dir in self.created_dirs.iter().rev() {
            let _ = fs::remove_dir(dir);
        }
    }
}

fn npm_launcher_env(home: &Path) -> BTreeMap<String, String> {
    BTreeMap::from([
        ("HOME".to_string(), home.display().to_string()),
        ("PDD_LAUNCHER".to_string(), "npm-native".to_string()),
        ("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string()),
    ])
}

fn write_minimal_package(dir: &Path, name: &str) {
    fs::create_dir_all(dir).unwrap();
    fs::write(
        dir.join("package.json"),
        format!(
            "{{\"name\":\"{name}\",\"version\":\"0.1.68\",\"bin\":{{\"pdd\":\"bin/pdd.mjs\"}}}}\n"
        ),
    )
    .unwrap();
}

#[test]
fn root_owned_global_npm_prefix_refuses_with_working_sudo_and_user_prefix_hints() {
    let _guard = ROOT_PREFIX_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let fixture = RootOwnedNpmFixture::create("@promptdriven/pdd")
        .expect("Unix test host must have a root-owned /tmp or /var/tmp directory");
    let tmp = tempfile::tempdir().unwrap();
    let home = tmp.path().join("home");
    fs::create_dir_all(&home).unwrap();
    let env = npm_launcher_env(&home);

    // Use a non-root invoking UID (even if the test runner executes as root).
    let non_root_uid = match pdd_infra::fs_safe::current_uid() {
        0 => 1000,
        u => u,
    };

    let classified = classify_install_kind(&fixture.package_root, &env, Some(Some(non_root_uid)));
    assert_eq!(classified.kind, "unowned-prefix");
    assert_eq!(
        classified.hint.as_deref(),
        Some("sudo npm install -g @promptdriven/pdd && pdd setup")
    );

    // Also test a symlinked package root pointing to the root-owned global install.
    let symlink_root = tmp.path().join("linked-pdd");
    symlink(&fixture.package_root, &symlink_root).unwrap();

    for (label, pkg_root, dry_run) in [
        ("update", fixture.package_root.as_path(), false),
        ("dry-run", fixture.package_root.as_path(), true),
        ("symlink-dry-run", symlink_root.as_path(), true),
    ] {
        let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
        let opts = CliUpdateOptions {
            env: &env,
            package_root: pkg_root,
            current_bin: None,
            home: Some(&home),
            cwd: tmp.path(),
            state_home: None,
            uid_override: Some(Some(non_root_uid)),
            fetch_override: Some(&|_| panic!("{label}: must not contact GitHub on refusal")),
            spawn_override: Some(&|program, _, _, _, _| {
                panic!("{label}: must not spawn {program} on refusal")
            }),
            skip_host_warnings: true,
            skip_delegated_setup: false,
        };
        let res = if dry_run {
            check_cli_update(&opts, &mut stdout, &mut stderr)
        } else {
            run_cli_update(&opts, &mut stdout, &mut stderr)
        };
        let out = String::from_utf8(stdout).unwrap();
        let err = String::from_utf8(stderr).unwrap();

        assert_eq!(res.exit_code, 1, "{label}: stderr={err}");
        assert!(out.is_empty(), "{label}: unexpected stdout={out}");
        assert!(
            err.contains("pdd update skips a non-user-owned npm prefix"),
            "{label}: {err}"
        );
        assert!(
            err.contains("Invariant: pdd update requires a supported, user-owned installation."),
            "{label}: {err}"
        );
        assert!(
            err.contains("sudo npm install -g @promptdriven/pdd && pdd setup"),
            "{label}: missing sudo npm fix: {err}"
        );
        assert!(
            err.contains("npm config set prefix ~/.npm-global"),
            "{label}: missing user prefix config: {err}"
        );
        assert!(
            err.contains("~/.npm-global/bin") && err.contains("PATH"),
            "{label}: missing PATH guidance: {err}"
        );
        assert!(
            err.contains("\n         npm install -g @promptdriven/pdd && pdd setup\n"),
            "{label}: missing user-prefix reinstall command: {err}"
        );
        assert!(
            err.contains("sudo npm uninstall -g @promptdriven/pdd"),
            "{label}: missing root-owned cleanup command: {err}"
        );
        assert!(
            !err.contains("sudo pdd upgrade") && !err.contains("sudo pdd update"),
            "{label}: must never suggest running pdd as root: {err}"
        );
        assert!(err.contains("Rerun: pdd --version"), "{label}: {err}");
    }
}

#[test]
fn root_owned_legacy_unscoped_npm_prefix_names_unscoped_uninstall() {
    let _guard = ROOT_PREFIX_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let fixture = RootOwnedNpmFixture::create("pdd")
        .expect("Unix test host must have a root-owned /tmp or /var/tmp directory");
    let tmp = tempfile::tempdir().unwrap();
    let home = tmp.path().join("home");
    fs::create_dir_all(&home).unwrap();
    let env = npm_launcher_env(&home);
    let non_root_uid = match pdd_infra::fs_safe::current_uid() {
        0 => 1000,
        u => u,
    };

    let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
    let res = check_cli_update(
        &CliUpdateOptions {
            env: &env,
            package_root: &fixture.package_root,
            current_bin: None,
            home: Some(&home),
            cwd: tmp.path(),
            state_home: None,
            uid_override: Some(Some(non_root_uid)),
            fetch_override: Some(&|_| panic!("must not contact GitHub on refusal")),
            spawn_override: Some(&|program, _, _, _, _| {
                panic!("must not spawn {program} on refusal")
            }),
            skip_host_warnings: true,
            skip_delegated_setup: false,
        },
        &mut stdout,
        &mut stderr,
    );
    let err = String::from_utf8(stderr).unwrap();
    assert_eq!(res.exit_code, 1, "{err}");
    assert!(
        err.contains("sudo npm install -g @promptdriven/pdd && pdd setup"),
        "{err}"
    );
    assert!(err.contains("sudo npm uninstall -g pdd\n"), "{err}");
    assert!(
        !err.contains("sudo npm uninstall -g @promptdriven/pdd"),
        "{err}"
    );
}

#[test]
fn non_root_foreign_owner_and_unowned_volta_do_not_suggest_sudo() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let home = root.join("home");
    fs::create_dir_all(&home).unwrap();
    let env = npm_launcher_env(&home);

    let npm_pkg = root.join("foreign-prefix/lib/node_modules/@promptdriven/pdd");
    write_minimal_package(&npm_pkg, "@promptdriven/pdd");

    let volta_pkg = root.join("foreign-volta/tools/image/packages/@promptdriven/pdd");
    write_minimal_package(&volta_pkg, "@promptdriven/pdd");

    let owner_uid = fs::metadata(&npm_pkg).unwrap().uid();
    let other_non_root_uid = owner_uid.saturating_add(1).max(1);

    let cases: Vec<(&str, &Path, u32)> = if owner_uid == 0 {
        // When running as root, only invoking_uid == 0 is non-sudo for root-owned dirs;
        // Volta unowned-prefix never suggests sudo regardless of owner UID.
        vec![("volta-unowned", volta_pkg.as_path(), other_non_root_uid)]
    } else {
        vec![
            (
                "foreign-non-root-npm",
                npm_pkg.as_path(),
                other_non_root_uid,
            ),
            ("root-invoking-user-npm", npm_pkg.as_path(), 0),
            ("volta-unowned", volta_pkg.as_path(), other_non_root_uid),
        ]
    };

    for (label, pkg_root, invoking_uid) in cases {
        let classified = classify_install_kind(pkg_root, &env, Some(Some(invoking_uid)));
        assert_eq!(classified.kind, "unowned-prefix", "{label}");
        assert_eq!(
            classified.hint.as_deref(),
            Some("npm install -g @promptdriven/pdd && pdd setup"),
            "{label}"
        );

        for dry_run in [false, true] {
            let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
            let opts = CliUpdateOptions {
                env: &env,
                package_root: pkg_root,
                current_bin: None,
                home: Some(&home),
                cwd: &root,
                state_home: None,
                uid_override: Some(Some(invoking_uid)),
                fetch_override: Some(&|_| panic!("{label}: must not contact GitHub on refusal")),
                spawn_override: Some(&|program, _, _, _, _| {
                    panic!("{label}: must not spawn {program} on refusal")
                }),
                skip_host_warnings: true,
                skip_delegated_setup: false,
            };
            let res = if dry_run {
                check_cli_update(&opts, &mut stdout, &mut stderr)
            } else {
                run_cli_update(&opts, &mut stdout, &mut stderr)
            };
            let err = String::from_utf8(stderr).unwrap();
            assert_eq!(res.exit_code, 1, "{label}/{dry_run}: {err}");
            assert!(
                !err.contains("sudo"),
                "{label}/{dry_run}: must not suggest sudo: {err}"
            );
            assert!(
                err.contains("npm install -g @promptdriven/pdd && pdd setup"),
                "{label}/{dry_run}: {err}"
            );
            assert!(
                err.contains("npm config set prefix ~/.npm-global"),
                "{label}/{dry_run}: {err}"
            );
            assert!(err.contains("directory owner"), "{label}/{dry_run}: {err}");
        }
    }
}
