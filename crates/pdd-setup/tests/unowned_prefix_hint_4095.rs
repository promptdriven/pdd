#![cfg(unix)]

use pdd_setup::install::kind::{classify_install_kind_with_owner_uid, quote_shell_arg};
use pdd_setup::install::update::{
    check_cli_update_with_owner_uid, run_cli_update_with_owner_uid, CliUpdateOptions,
};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::symlink;
use std::path::Path;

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
fn root_owned_global_npm_prefix_refuses_with_quoted_prefix_sudo_and_user_prefix_hints() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let home = root.join("home");
    fs::create_dir_all(&home).unwrap();
    let env = npm_launcher_env(&home);

    let prefix = root.join("usr/local");
    let pkg_root = prefix.join("lib/node_modules/@promptdriven/pdd");
    write_minimal_package(&pkg_root, "@promptdriven/pdd");

    let symlink_root = root.join("linked-pdd");
    symlink(&pkg_root, &symlink_root).unwrap();

    let quoted_prefix = quote_shell_arg(&prefix.to_string_lossy());
    let expected_sudo_install =
        format!("sudo npm install -g --prefix {quoted_prefix} @promptdriven/pdd && pdd setup");
    let expected_sudo_uninstall =
        format!("sudo npm uninstall -g --prefix {quoted_prefix} @promptdriven/pdd");

    let owner_cases: [(&str, u32, u32); 3] = [
        ("both-root", 0, 0),
        ("prefix-only-root", 1000, 0),
        ("pkg-only-root", 0, 1000),
    ];

    for (owner_case, pkg_uid, prefix_uid) in owner_cases {
        let owner_lookup = |path: &Path, _meta: &fs::Metadata| {
            if path == pkg_root {
                pkg_uid
            } else {
                prefix_uid
            }
        };

        let classified = classify_install_kind_with_owner_uid(
            &pkg_root,
            &env,
            Some(Some(1000)),
            Some(&owner_lookup),
        );
        assert_eq!(classified.kind, "unowned-prefix", "{owner_case}");
        assert_eq!(
            classified.package_name.as_deref(),
            Some("@promptdriven/pdd"),
            "{owner_case}"
        );
        assert!(!classified.is_legacy_unscoped, "{owner_case}");
        assert_eq!(
            classified.hint.as_deref(),
            Some(expected_sudo_install.as_str()),
            "{owner_case}"
        );

        for (label, target_root, dry_run) in [
            ("update", pkg_root.as_path(), false),
            ("dry-run", pkg_root.as_path(), true),
            ("symlink-dry-run", symlink_root.as_path(), true),
        ] {
            let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
            let opts = CliUpdateOptions {
                env: &env,
                package_root: target_root,
                current_bin: None,
                home: Some(&home),
                cwd: &root,
                state_home: None,
                uid_override: Some(Some(1000)),
                fetch_override: Some(&|_| {
                    panic!("{owner_case}/{label}: must not contact GitHub on refusal")
                }),
                spawn_override: Some(&|program, _, _, _, _| {
                    panic!("{owner_case}/{label}: must not spawn {program} on refusal")
                }),
                skip_host_warnings: true,
                skip_delegated_setup: false,
            };
            let res = if dry_run {
                check_cli_update_with_owner_uid(
                    &opts,
                    Some(&owner_lookup),
                    &mut stdout,
                    &mut stderr,
                )
            } else {
                run_cli_update_with_owner_uid(&opts, Some(&owner_lookup), &mut stdout, &mut stderr)
            };
            let out = String::from_utf8(stdout).unwrap();
            let err = String::from_utf8(stderr).unwrap();

            assert_eq!(res.exit_code, 1, "{owner_case}/{label}: stderr={err}");
            assert!(
                out.is_empty(),
                "{owner_case}/{label}: unexpected stdout={out}"
            );
            assert!(
                err.contains("pdd update skips a non-user-owned npm prefix"),
                "{owner_case}/{label}: {err}"
            );
            assert!(
                err.contains(
                    "Invariant: pdd update requires a supported, user-owned installation."
                ),
                "{owner_case}/{label}: {err}"
            );
            assert!(
                err.contains(&expected_sudo_install),
                "{owner_case}/{label}: missing prefixed sudo install fix: {err}"
            );
            assert!(
                err.contains("npm config set prefix ~/.npm-global"),
                "{owner_case}/{label}: missing user prefix config: {err}"
            );
            assert!(
                err.contains("~/.npm-global/bin") && err.contains("PATH"),
                "{owner_case}/{label}: missing PATH guidance: {err}"
            );
            assert!(
                err.contains("\n         npm install -g @promptdriven/pdd && pdd setup\n"),
                "{owner_case}/{label}: missing user-prefix reinstall command: {err}"
            );
            assert!(
                err.contains(&format!("\n         {expected_sudo_uninstall}\n")),
                "{owner_case}/{label}: missing prefixed root-owned cleanup command: {err}"
            );
            assert!(
                !err.contains("sudo pdd upgrade") && !err.contains("sudo pdd update"),
                "{owner_case}/{label}: must never suggest running pdd as root: {err}"
            );
            assert!(
                err.contains("Rerun: pdd --version"),
                "{owner_case}/{label}: {err}"
            );
        }
    }
}

#[test]
fn root_owned_prefix_with_spaces_and_quotes_is_shell_quoted() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let home = root.join("home");
    fs::create_dir_all(&home).unwrap();
    let env = npm_launcher_env(&home);

    let prefix = root.join("root's npm prefix");
    let pkg_root = prefix.join("lib/node_modules/@promptdriven/pdd");
    write_minimal_package(&pkg_root, "@promptdriven/pdd");

    let quoted_prefix = quote_shell_arg(&prefix.to_string_lossy());
    assert!(
        quoted_prefix.contains("'\\''"),
        "expected POSIX single-quote escaping: {quoted_prefix}"
    );
    let root_owner = |_: &Path, _: &fs::Metadata| 0u32;

    let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
    let res = check_cli_update_with_owner_uid(
        &CliUpdateOptions {
            env: &env,
            package_root: &pkg_root,
            current_bin: None,
            home: Some(&home),
            cwd: &root,
            state_home: None,
            uid_override: Some(Some(1000)),
            fetch_override: Some(&|_| panic!("must not contact GitHub on refusal")),
            spawn_override: Some(&|program, _, _, _, _| {
                panic!("must not spawn {program} on refusal")
            }),
            skip_host_warnings: true,
            skip_delegated_setup: false,
        },
        Some(&root_owner),
        &mut stdout,
        &mut stderr,
    );
    let err = String::from_utf8(stderr).unwrap();
    assert_eq!(res.exit_code, 1, "{err}");
    assert!(
        err.contains(&format!(
            "sudo npm install -g --prefix {quoted_prefix} @promptdriven/pdd && pdd setup"
        )),
        "{err}"
    );
    assert!(
        err.contains(&format!(
            "sudo npm uninstall -g --prefix {quoted_prefix} @promptdriven/pdd\n"
        )),
        "{err}"
    );
}

#[test]
fn root_owned_legacy_unscoped_npm_prefix_uninstalls_pdd_before_installing_scoped() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let home = root.join("home");
    fs::create_dir_all(&home).unwrap();
    let env = npm_launcher_env(&home);

    let prefix = root.join("usr/local");
    let pkg_root = prefix.join("lib/node_modules/pdd");
    write_minimal_package(&pkg_root, "pdd");

    let quoted_prefix = quote_shell_arg(&prefix.to_string_lossy());
    let root_owner = |_: &Path, _: &fs::Metadata| 0u32;

    let classified =
        classify_install_kind_with_owner_uid(&pkg_root, &env, Some(Some(1000)), Some(&root_owner));
    assert_eq!(classified.kind, "unowned-prefix");
    assert_eq!(classified.package_name.as_deref(), Some("pdd"));
    assert!(classified.is_legacy_unscoped);

    let expected_one_off = format!(
        "sudo npm uninstall -g --prefix {quoted_prefix} pdd && sudo npm install -g --prefix {quoted_prefix} @promptdriven/pdd && pdd setup"
    );
    let expected_cleanup = format!("sudo npm uninstall -g --prefix {quoted_prefix} pdd\n");
    assert_eq!(classified.hint.as_deref(), Some(expected_one_off.as_str()));

    let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
    let res = check_cli_update_with_owner_uid(
        &CliUpdateOptions {
            env: &env,
            package_root: &pkg_root,
            current_bin: None,
            home: Some(&home),
            cwd: &root,
            state_home: None,
            uid_override: Some(Some(1000)),
            fetch_override: Some(&|_| panic!("must not contact GitHub on refusal")),
            spawn_override: Some(&|program, _, _, _, _| {
                panic!("must not spawn {program} on refusal")
            }),
            skip_host_warnings: true,
            skip_delegated_setup: false,
        },
        Some(&root_owner),
        &mut stdout,
        &mut stderr,
    );
    let err = String::from_utf8(stderr).unwrap();
    assert_eq!(res.exit_code, 1, "{err}");
    assert!(err.contains(&expected_one_off), "{err}");
    assert!(err.contains(&expected_cleanup), "{err}");
    assert!(
        !err.contains("sudo npm uninstall -g --prefix") || err.contains(&expected_cleanup),
        "{err}"
    );
    assert!(
        !err.contains(&format!(
            "sudo npm uninstall -g --prefix {quoted_prefix} @promptdriven/pdd"
        )),
        "{err}"
    );
}

#[test]
fn non_root_foreign_owner_root_invoker_and_unowned_volta_never_suggest_sudo() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let home = root.join("home");
    fs::create_dir_all(&home).unwrap();
    let env = npm_launcher_env(&home);

    let npm_pkg = root.join("foreign-prefix/lib/node_modules/@promptdriven/pdd");
    write_minimal_package(&npm_pkg, "@promptdriven/pdd");

    let volta_pkg = root.join("foreign-volta/tools/image/packages/@promptdriven/pdd");
    write_minimal_package(&volta_pkg, "@promptdriven/pdd");

    let cases: [(&str, &Path, u32, u32); 4] = [
        ("foreign-non-root-npm", npm_pkg.as_path(), 1000, 1001),
        ("root-invoking-user-npm", npm_pkg.as_path(), 0, 1000),
        ("volta-foreign-non-root", volta_pkg.as_path(), 1000, 1001),
        ("volta-root-owned", volta_pkg.as_path(), 1000, 0),
    ];

    for (label, pkg_root, invoking_uid, dir_owner_uid) in cases {
        let owner_lookup = |_: &Path, _: &fs::Metadata| dir_owner_uid;
        let classified = classify_install_kind_with_owner_uid(
            pkg_root,
            &env,
            Some(Some(invoking_uid)),
            Some(&owner_lookup),
        );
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
                check_cli_update_with_owner_uid(
                    &opts,
                    Some(&owner_lookup),
                    &mut stdout,
                    &mut stderr,
                )
            } else {
                run_cli_update_with_owner_uid(&opts, Some(&owner_lookup), &mut stdout, &mut stderr)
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

#[test]
fn unowned_prefix_at_default_npm_global_falls_back_to_distinct_user_prefix() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let home = root.join("home");
    let npm_global = home.join(".npm-global");
    let pkg_root = npm_global.join("lib/node_modules/@promptdriven/pdd");
    write_minimal_package(&pkg_root, "@promptdriven/pdd");
    let env = npm_launcher_env(&home);
    let quoted_prefix = quote_shell_arg(&npm_global.to_string_lossy());

    // 1. Root-owned `~/.npm-global` must NOT tell the user to set prefix to `~/.npm-global`
    // and then uninstall from `~/.npm-global`; it falls back to `~/.local/npm-global`.
    let root_owner = |_: &Path, _: &fs::Metadata| 0u32;
    for (label, home_opt) in [("explicit-home", Some(home.as_path())), ("env-home", None)] {
        let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
        let res = check_cli_update_with_owner_uid(
            &CliUpdateOptions {
                env: &env,
                package_root: &pkg_root,
                current_bin: None,
                home: home_opt,
                cwd: &root,
                state_home: None,
                uid_override: Some(Some(1000)),
                fetch_override: Some(&|_| panic!("{label}: must not contact GitHub on refusal")),
                spawn_override: Some(&|program, _, _, _, _| {
                    panic!("{label}: must not spawn {program} on refusal")
                }),
                skip_host_warnings: true,
                skip_delegated_setup: false,
            },
            Some(&root_owner),
            &mut stdout,
            &mut stderr,
        );
        let err = String::from_utf8(stderr).unwrap();
        assert_eq!(res.exit_code, 1, "{label}: {err}");
        assert!(
            err.contains(&format!(
                "sudo npm install -g --prefix {quoted_prefix} @promptdriven/pdd && pdd setup"
            )),
            "{label}: {err}"
        );
        assert!(
            err.contains("npm config set prefix ~/.local/npm-global"),
            "{label}: expected fallback prefix ~/.local/npm-global: {err}"
        );
        assert!(
            err.contains("export PATH=\"$HOME/.local/npm-global/bin:$PATH\""),
            "{label}: expected fallback PATH export: {err}"
        );
        assert!(
            !err.contains("npm config set prefix ~/.npm-global"),
            "{label}: must not collide with detected ~/.npm-global prefix: {err}"
        );
        assert!(
            err.contains(&format!(
                "sudo npm uninstall -g --prefix {quoted_prefix} @promptdriven/pdd\n"
            )),
            "{label}: expected uninstall of detected root-owned prefix: {err}"
        );
    }

    // 2. Non-root foreign owner of `~/.npm-global` also falls back to `~/.local/npm-global` without sudo.
    let foreign_owner = |_: &Path, _: &fs::Metadata| 1001u32;
    let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
    let res = run_cli_update_with_owner_uid(
        &CliUpdateOptions {
            env: &env,
            package_root: &pkg_root,
            current_bin: None,
            home: Some(&home),
            cwd: &root,
            state_home: None,
            uid_override: Some(Some(1000)),
            fetch_override: Some(&|_| panic!("must not contact GitHub on refusal")),
            spawn_override: Some(&|program, _, _, _, _| {
                panic!("must not spawn {program} on refusal")
            }),
            skip_host_warnings: true,
            skip_delegated_setup: false,
        },
        Some(&foreign_owner),
        &mut stdout,
        &mut stderr,
    );
    let err = String::from_utf8(stderr).unwrap();
    assert_eq!(res.exit_code, 1, "{err}");
    assert!(!err.contains("sudo"), "{err}");
    assert!(
        err.contains("npm config set prefix ~/.local/npm-global"),
        "{err}"
    );
    assert!(
        !err.contains("npm config set prefix ~/.npm-global"),
        "{err}"
    );
}
