//! Rust ports of the setup-area JS tests (volta-update-3628, session-skills, agent-mcp-setup,
//! agent-config, project-setup, doctor, path-diagnostic, release-notice, cli-ux-polish,
//! cli-update). Every test uses temp folders, fake tool commands and no network.
#![allow(dead_code, unused_imports)]

use pdd_infra::subprocess::{run_direct_command, ExecResult};
use pdd_infra::toml_util::parse_toml_to_json;
use pdd_setup::doctor::{collect_doctor_report, format_doctor_report, DoctorOptions};
use pdd_setup::install::kind::{
    classify_install_kind, detect_global_install_prefix, format_npm_install_command,
    has_legacy_unscoped_pdd, is_legacy_unscoped_pdd_dir, npm_command_for_install,
    resolve_installed_bin_entry, scrub_volta_env, InstallClassification,
};
use pdd_setup::install::path_diag::{
    diagnose_host_installs, format_dual_install_warnings, shorten_home_path, DiagnoseHostOptions,
    ProbeSpawnFn,
};
use pdd_setup::install::update::{
    run_cli_update, CliUpdateOptions, CliUpdateResult, GithubFetchFn,
};
use pdd_setup::mcp::{load_agent_definitions, setup_agent_mcp, SetupMcpOptions};
use pdd_setup::project::detect_project_stack;
use pdd_setup::release::{
    check_release_notice, parse_release_version, pick_latest_release, ReleaseNoticeOptions,
};
use pdd_setup::skills::{
    find_skills, setup_skills, sync_owned_user_skills, SetupSkillsOptions, SyncSkillsOptions,
    BUNDLED_VERSION,
};
use serde_json::{json, Value};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, VecDeque};
use std::fs;
use std::io::{BufRead, Cursor, Read};
use std::os::unix::fs::{symlink, MetadataExt};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::Instant;

type Calls = RefCell<Vec<(String, Vec<String>, BTreeMap<String, String>)>>;
/// Files to write, then the expected language and test command.
type StackCase<'a> = (&'a [(&'a str, &'a str)], Option<&'a str>, Option<&'a str>);

fn s(path: &Path) -> String {
    path.to_string_lossy().into_owned()
}

fn temp_root() -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(dir.path()).unwrap();
    (dir, root)
}

fn env_of(pairs: &[(&str, &str)]) -> BTreeMap<String, String> {
    pairs
        .iter()
        .map(|(k, v)| (k.to_string(), v.to_string()))
        .collect()
}

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

#[path = "../../test-support/executable.rs"]
mod test_executable;

fn make_exec(path: &Path, body: &str) {
    with_update_lock(|| test_executable::write_executable(path, body, 0o755));
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap()
}

fn read_json(path: &Path) -> Value {
    serde_json::from_str(&read(path)).unwrap()
}

fn sh(script: &str, cwd: &Path) -> ExecResult {
    run_direct_command(
        "/bin/sh",
        &["-c".to_string(), script.to_string()],
        cwd,
        &BTreeMap::new(),
        10_000,
    )
}

/// The npm platform package that `pdd update` requires after an install (nested layout).
fn write_platform_package(pkg_root: &Path, version: &str) {
    let platform = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("linux", "x86_64") => "linux-x64",
        ("linux", "aarch64") => "linux-arm64",
        ("macos", "x86_64") => "darwin-x64",
        ("macos", "aarch64") => "darwin-arm64",
        _ => return,
    };
    let native = pkg_root
        .join("node_modules/@promptdriven")
        .join(format!("pdd-{platform}"));
    write(
        &native.join("package.json"),
        &json!({"name": format!("@promptdriven/pdd-{platform}"), "version": version}).to_string(),
    );
    make_exec(&native.join("bin/pdd"), "#!/bin/sh\nexit 0\n");
}

fn write_pkg_json(pkg_root: &Path, name: &str, version: &str, bin: &str) {
    write(
        &pkg_root.join("package.json"),
        &json!({"name": name, "version": version, "bin": {"pdd": bin}}).to_string(),
    );
}

/// `<root>/.volta/tools/image/packages/<name>[/lib/node_modules/<name>]` with `bin/pdd.mjs`.
fn volta_package(root: &Path, name: &str, version: &str, flat: bool) -> PathBuf {
    let volta_home = root.join(".volta");
    make_exec(&volta_home.join("bin/npm"), "#!/bin/sh\nexit 0\n");
    let rel = if flat {
        format!("tools/image/packages/{name}")
    } else {
        format!("tools/image/packages/{name}/lib/node_modules/{name}")
    };
    let pkg = volta_home.join(rel);
    make_exec(&pkg.join("bin/pdd.mjs"), "#!/usr/bin/env node\n");
    write_pkg_json(&pkg, name, version, "bin/pdd.mjs");
    pkg
}

fn update_opts<'a>(
    env: &'a BTreeMap<String, String>,
    package_root: &'a Path,
    root: &'a Path,
    state: &'a Path,
    fetch: GithubFetchFn<'a>,
    spawn: ProbeSpawnFn<'a>,
    skip_delegated_setup: bool,
) -> CliUpdateOptions<'a> {
    CliUpdateOptions {
        env,
        package_root,
        current_bin: None,
        home: Some(root),
        cwd: root,
        state_home: Some(state),
        uid_override: None,
        fetch_override: Some(fetch),
        spawn_override: Some(spawn),
        skip_host_warnings: true,
        skip_delegated_setup,
    }
}

/// Serializes `run_update` and `make_exec` (which spawns `cp` via `test_executable`)
/// across test threads so no sibling thread can `fork()+exec` while `.pdd-update.lock`'s
/// `flock` FD is open. Re-entrant per thread so `spawn_override` callbacks that call
/// `write_platform_package`/`make_exec` inside `run_update` never deadlock.
static UPDATE_LOCK: Mutex<()> = Mutex::new(());
thread_local! {
    static UPDATE_LOCK_DEPTH: Cell<usize> = const { Cell::new(0) };
}

fn with_update_lock<T>(f: impl FnOnce() -> T) -> T {
    struct DepthGuard;
    impl Drop for DepthGuard {
        fn drop(&mut self) {
            UPDATE_LOCK_DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
        }
    }
    let already_held = UPDATE_LOCK_DEPTH.with(|d| d.get() > 0);
    let _guard = if already_held {
        None
    } else {
        Some(UPDATE_LOCK.lock().unwrap_or_else(|e| e.into_inner()))
    };
    UPDATE_LOCK_DEPTH.with(|d| d.set(d.get() + 1));
    let _depth = DepthGuard;
    f()
}

fn run_update(opts: &CliUpdateOptions<'_>) -> (CliUpdateResult, String, String) {
    with_update_lock(|| {
        let mut out = Vec::new();
        let mut err = Vec::new();
        let res = run_cli_update(opts, &mut out, &mut err);
        (
            res,
            String::from_utf8(out).unwrap(),
            String::from_utf8(err).unwrap(),
        )
    })
}

const VOLTA_DIRTY_KEYS: [&str; 4] = [
    "_VOLTA_TOOL_RECURSION",
    "VOLTA_UNSAFE_GLOBAL",
    "npm_config_prefix",
    "NPM_CONFIG_PREFIX",
];

// test/volta-update-3628.test.mjs (#3628 classify) and test/cli-update.test.mjs (#3474 guards).
#[test]
fn volta_installs_classify_by_volta_home_and_legacy_unscoped_guards_hold() {
    let (_tmp, root) = temp_root();
    let volta_home = root.join(".volta");
    let scoped = volta_package(&root, "@promptdriven/pdd", "0.1.41", false);
    let with_env =
        classify_install_kind(&scoped, &env_of(&[("VOLTA_HOME", &s(&volta_home))]), None);
    assert_eq!(with_env.kind, "volta");
    assert_eq!(with_env.volta_home.as_deref(), Some(volta_home.as_path()));
    assert_eq!(with_env.prefix.as_deref(), Some(volta_home.as_path()));
    assert_eq!(with_env.npm_bin, Some(volta_home.join("bin/npm")));
    assert_eq!(with_env.package_name.as_deref(), Some("@promptdriven/pdd"));
    assert!(!with_env.is_legacy_unscoped);
    assert_eq!(
        with_env.real_package_root.as_deref(),
        Some(scoped.as_path())
    );

    // Without VOLTA_HOME the home comes from the package path.
    let derived = detect_global_install_prefix(&scoped, &BTreeMap::new(), None).unwrap();
    assert_eq!(derived.kind, "volta");
    assert_eq!(derived.volta_home.as_deref(), Some(volta_home.as_path()));

    // A folder that another user owns is refused.
    let uid = fs::metadata(&scoped).unwrap().uid();
    let foreign = classify_install_kind(&scoped, &BTreeMap::new(), Some(Some(uid + 1)));
    assert_eq!(foreign.kind, "unowned-prefix");
    assert!(detect_global_install_prefix(&scoped, &BTreeMap::new(), Some(Some(uid + 1))).is_none());

    // The flat image layout is Volta too; an unscoped `pdd` under Volta is the legacy package.
    let (_tmp2, flat_root) = temp_root();
    let flat = volta_package(&flat_root, "@promptdriven/pdd", "0.1.41", true);
    assert_eq!(
        classify_install_kind(&flat, &BTreeMap::new(), None).kind,
        "volta"
    );
    let (_tmp3, legacy_root) = temp_root();
    let legacy_pkg = volta_package(&legacy_root, "pdd", "0.1.40", false);
    let legacy = classify_install_kind(&legacy_pkg, &BTreeMap::new(), None);
    assert_eq!(legacy.kind, "volta");
    assert_eq!(legacy.package_name.as_deref(), Some("pdd"));
    assert!(legacy.is_legacy_unscoped);
    assert!(has_legacy_unscoped_pdd(&legacy, None));

    // #3474: only a real, unlinked, non-checkout `pdd` package with bin/pdd.mjs is the legacy package.
    let npm_global = |prefix: &Path| InstallClassification {
        kind: "npm-global".to_string(),
        prefix: Some(prefix.to_path_buf()),
        volta_home: None,
        npm_bin: None,
        package_name: None,
        is_legacy_unscoped: false,
        real_package_root: None,
        hint: None,
    };
    let legacy_dir = |prefix: &Path| {
        let dir = prefix.join("lib/node_modules/pdd");
        make_exec(&dir.join("bin/pdd.mjs"), "#!/usr/bin/env node\n");
        write_pkg_json(&dir, "pdd", "0.1.31", "./bin/pdd.mjs");
        dir
    };
    let real = root.join("guards/real");
    legacy_dir(&real);
    assert!(has_legacy_unscoped_pdd(&npm_global(&real), None));

    let unrelated = root.join("guards/unrelated");
    write_pkg_json(
        &unrelated.join("lib/node_modules/pdd"),
        "pdd",
        "2.0.0",
        "cli.js",
    );
    let dangling = root.join("guards/dangling");
    fs::create_dir_all(dangling.join("bin")).unwrap();
    symlink(
        "../lib/node_modules/pdd/bin/pdd.mjs",
        dangling.join("bin/pdd"),
    )
    .unwrap();
    let linked = root.join("guards/linked");
    let target = legacy_dir(&root.join("guards/link-target"));
    fs::create_dir_all(linked.join("lib/node_modules")).unwrap();
    symlink(&target, linked.join("lib/node_modules/pdd")).unwrap();
    let checkout = root.join("guards/checkout");
    fs::create_dir_all(legacy_dir(&checkout).join(".git")).unwrap();
    for prefix in [&unrelated, &dangling, &linked, &checkout] {
        assert!(
            !has_legacy_unscoped_pdd(&npm_global(prefix), None),
            "{}",
            prefix.display()
        );
    }
    assert!(!is_legacy_unscoped_pdd_dir(
        &linked.join("lib/node_modules/pdd"),
        None
    ));
}

// test/volta-update-3628.test.mjs: scrubVoltaEnv.
#[test]
fn scrub_volta_env_drops_volta_recursion_and_npm_prefix_and_sets_volta_home() {
    let env = env_of(&[
        ("PATH", "/usr/bin"),
        ("HOME", "/home/dev"),
        ("_VOLTA_TOOL_RECURSION", "1"),
        ("VOLTA_UNSAFE_GLOBAL", "1"),
        ("npm_config_prefix", "/bad/prefix"),
        ("NPM_CONFIG_PREFIX", "/also/bad"),
        ("Npm_Config_Prefix", "/mixed/case"),
        ("VOLTA_HOME", "/wrong/volta"),
    ]);
    let cleaned = scrub_volta_env(&env, Some(Path::new("/real/.volta")));
    assert_eq!(
        cleaned,
        env_of(&[
            ("HOME", "/home/dev"),
            ("PATH", "/usr/bin"),
            ("VOLTA_HOME", "/real/.volta")
        ])
    );
    assert_eq!(
        scrub_volta_env(&env, None)
            .get("VOLTA_HOME")
            .map(String::as_str),
        Some("/wrong/volta")
    );
}

// test/volta-update-3628.test.mjs: scoped Volta update, delegated setup, failure texts.
#[test]
fn volta_update_runs_volta_npm_without_prefix_and_with_a_scrubbed_env() {
    let (_tmp, root) = temp_root();
    let volta_home = root.join(".volta");
    let npm_bin = s(&volta_home.join("bin/npm"));
    let pkg = volta_package(&root, "@promptdriven/pdd", "0.1.40", false);
    // A native entry: `pdd update` runs its `setup --update` (it never runs a .mjs entry).
    make_exec(&pkg.join("bin/pdd"), "#!/bin/sh\nexit 0\n");
    write_pkg_json(&pkg, "@promptdriven/pdd", "0.1.40", "bin/pdd");
    write_platform_package(&pkg, "0.1.40");
    let state = root.join("state");
    let mut env = env_of(&[
        ("HOME", &s(&root)),
        ("PDD_STATE_DIR", &s(&state)),
        ("VOLTA_HOME", &s(&volta_home)),
        ("_VOLTA_TOOL_RECURSION", "1"),
        ("VOLTA_UNSAFE_GLOBAL", "1"),
        ("NPM_CONFIG_PREFIX", "/also/bad"),
    ]);
    env.insert("npm_config_prefix".into(), s(&pkg));

    let calls: Calls = RefCell::new(Vec::new());
    let release = RefCell::new("0.2.0".to_string());
    let install_reply = RefCell::new("exit 0".to_string());
    let view_reply = RefCell::new(None::<String>);
    let fetch = |_: &str| -> Result<Value, String> {
        Ok(json!([{"tag_name": format!("v{}", release.borrow())}]))
    };
    let spawn = |cmd: &str, args: &[String], cwd: &Path, env: &BTreeMap<String, String>, _: u64| {
        calls
            .borrow_mut()
            .push((cmd.to_string(), args.to_vec(), env.clone()));
        let script = match args[0].as_str() {
            "view" => view_reply
                .borrow()
                .clone()
                .unwrap_or_else(|| format!("printf '\"%s\"' {}", release.borrow())),
            "install" => {
                if install_reply.borrow().as_str() == "exit 0" {
                    let next_version = release.borrow().clone();
                    write_pkg_json(&pkg, "@promptdriven/pdd", &next_version, "bin/pdd");
                    write_platform_package(&pkg, &next_version);
                }
                install_reply.borrow().clone()
            }
            _ => "exit 0".to_string(),
        };
        sh(&script, cwd)
    };
    let opts = update_opts(&env, &pkg, &root, &state, &fetch, &spawn, false);
    let (res, out, err) = run_update(&opts);
    assert_eq!(res.exit_code, 0, "{err}");
    assert!(res.cli_updated);
    assert_eq!(res.from_version.as_deref(), Some("0.1.40"));
    assert_eq!(res.to_version.as_deref(), Some("0.2.0"));
    assert!(out.contains("Updated pdd 0.1.40 -> 0.2.0"), "{out}");
    let seen = calls.take();
    let shape: Vec<(&str, &str)> = seen
        .iter()
        .map(|(cmd, args, _)| (cmd.as_str(), args[0].as_str()))
        .collect();
    let entry = s(&pkg.join("bin/pdd"));
    assert_eq!(
        shape,
        [
            (npm_bin.as_str(), "view"),
            (npm_bin.as_str(), "install"),
            (entry.as_str(), "setup")
        ]
    );
    assert_eq!(
        seen[1].1,
        [
            "install",
            "-g",
            "--ignore-scripts",
            "--no-audit",
            "--no-fund",
            "--include=optional",
            "@promptdriven/pdd@0.2.0"
        ]
    );
    assert_eq!(seen[2].1, ["setup", "--update"]);
    for (_, args, child_env) in &seen {
        assert!(!args.iter().any(|a| a == "--prefix"), "{args:?}");
        for key in VOLTA_DIRTY_KEYS {
            assert!(!child_env.contains_key(key), "{key} reached {args:?}");
        }
        assert_eq!(child_env.get("VOLTA_HOME"), Some(&s(&volta_home)));
    }

    // Failure texts under Volta never suggest `--prefix`.
    let cases = [
        // npm refuses to overwrite an existing bin/pdd.
        (
            "0.3.0",
            None,
            "echo 'npm error code EEXIST' >&2; echo 'File exists' >&2; exit 1",
            "npm install -g --ignore-scripts @promptdriven/pdd@0.3.0 && pdd setup",
        ),
        // The registry cannot be read and the install then fails too.
        (
            "0.4.0",
            Some("echo 'network timeout' >&2; exit 1"),
            "echo 'network timeout' >&2; exit 1",
            "network timeout",
        ),
        // A killed npm is a failure, never a success.
        ("0.3.0", None, "kill -9 $$", "killed by SIGKILL"),
    ];
    for (version, view, install, needle) in cases {
        *release.borrow_mut() = version.to_string();
        *view_reply.borrow_mut() = view.map(str::to_string);
        *install_reply.borrow_mut() = install.to_string();
        let (res, _, err) = run_update(&opts);
        assert_eq!(res.exit_code, 1, "{install}: {err}");
        assert!(!res.cli_updated);
        assert!(err.contains(needle), "{needle}: {err}");
        assert!(
            !err.contains("--prefix") && !err.contains("github:"),
            "{err}"
        );
        assert_eq!(read_json(&pkg.join("package.json"))["version"], "0.2.0");
    }
    assert!(calls.borrow().iter().all(|(cmd, ..)| cmd == &npm_bin));
}

// test/volta-update-3628.test.mjs and PR #3969: the legacy unscoped Volta migration stays fail-closed.
#[test]
fn legacy_volta_migration_never_uninstalls_without_a_readable_registry_version() {
    let (_tmp, base_root) = temp_root();
    let setup_phase = |name: &str| {
        let root = base_root.join(name);
        let volta_home = root.join(".volta");
        let legacy = volta_package(&root, "pdd", "0.2.0", false);
        let scoped = volta_home
            .join("tools/image/packages/@promptdriven/pdd/lib/node_modules/@promptdriven/pdd");
        write_pkg_json(&scoped, "@promptdriven/pdd", "0.1.99", "bin/pdd.mjs");
        let state = root.join("state");
        let env = env_of(&[
            ("HOME", &s(&root)),
            ("PDD_STATE_DIR", &s(&state)),
            ("_VOLTA_TOOL_RECURSION", "1"),
            ("VOLTA_UNSAFE_GLOBAL", "1"),
            ("npm_config_prefix", "/stale/prefix"),
        ]);
        (root, volta_home, legacy, scoped, state, env)
    };

    let calls: Calls = RefCell::new(Vec::new());
    let release = RefCell::new(String::new());
    let view = RefCell::new(String::new());
    let uninstall = RefCell::new(String::new());
    let active_volta_home = RefCell::new(PathBuf::new());
    let active_scoped = RefCell::new(PathBuf::new());
    let fetch = |_: &str| -> Result<Value, String> {
        Ok(json!([{"tag_name": format!("v{}", release.borrow())}]))
    };
    let spawn = |cmd: &str, args: &[String], cwd: &Path, env: &BTreeMap<String, String>, _: u64| {
        calls
            .borrow_mut()
            .push((cmd.to_string(), args.to_vec(), env.clone()));
        let script = match args[0].as_str() {
            "view" => view.borrow().clone(),
            "uninstall" => {
                if uninstall.borrow().as_str() == "exit 0" {
                    fs::remove_dir_all(active_volta_home.borrow().join("tools/image/packages/pdd"))
                        .unwrap();
                }
                uninstall.borrow().clone()
            }
            "install" => {
                let scoped = active_scoped.borrow().clone();
                write_pkg_json(&scoped, "@promptdriven/pdd", "0.2.0", "bin/pdd.mjs");
                write_platform_package(&scoped, "0.2.0");
                "exit 0".to_string()
            }
            other => panic!("unexpected npm action {other}"),
        };
        sh(&script, cwd)
    };

    // npm does not serve the release yet (empty reply): keep the unscoped package.
    // An unreadable reply or a lookup error stops before the uninstall (exit 1).
    // Each iteration uses its own Volta prefix so `<volta_home>/.pdd-update.lock` is never reused.
    for (idx, (reply, code)) in [
        ("exit 0", 0),
        ("printf '[]'", 1),
        ("echo 'npm error code ECONNRESET' >&2; exit 1", 1),
    ]
    .into_iter()
    .enumerate()
    {
        let (root, volta_home, legacy, scoped, state, env) = setup_phase(&format!("iter-{idx}"));
        *active_volta_home.borrow_mut() = volta_home;
        *active_scoped.borrow_mut() = scoped;
        let opts = update_opts(&env, &legacy, &root, &state, &fetch, &spawn, true);
        *release.borrow_mut() = "0.2.1".into();
        *view.borrow_mut() = reply.into();
        let (res, _, err) = run_update(&opts);
        assert_eq!(res.exit_code, code, "{reply}: {err}");
        assert!(!res.cli_updated);
        assert_eq!(res.to_version.as_deref(), Some("0.2.0"), "{reply}: {err}");
        let actions: Vec<String> = calls.take().into_iter().map(|c| c.1[0].clone()).collect();
        assert_eq!(actions, ["view"], "{reply}");
        if code == 1 {
            assert!(err.contains("could not check the npm registry"), "{err}");
        }
        assert!(legacy.join("package.json").is_file());
    }

    // A failed uninstall stops with a Volta-safe manual command.
    {
        let (root, volta_home, legacy, scoped, state, env) = setup_phase("uninstall-fail");
        *active_volta_home.borrow_mut() = volta_home;
        *active_scoped.borrow_mut() = scoped;
        let opts = update_opts(&env, &legacy, &root, &state, &fetch, &spawn, true);
        *release.borrow_mut() = "0.2.0".into();
        *view.borrow_mut() = "printf '\"0.2.0\"'".into();
        *uninstall.borrow_mut() = "echo 'npm error EACCES' >&2; exit 1".into();
        let (res, _, err) = run_update(&opts);
        assert_eq!(res.exit_code, 1);
        assert!(
            err.contains("npm uninstall -g pdd && npm install -g --ignore-scripts @promptdriven/pdd@0.2.0 && pdd setup"),
            "{err}"
        );
        assert!(!err.contains("--prefix"));
        calls.take();
    }

    // npm serves the release: view, uninstall, install, all through <voltaHome>/bin/npm.
    let (root, volta_home, legacy, scoped, state, env) = setup_phase("uninstall-ok");
    let npm_bin = s(&volta_home.join("bin/npm"));
    *active_volta_home.borrow_mut() = volta_home.clone();
    *active_scoped.borrow_mut() = scoped;
    let opts = update_opts(&env, &legacy, &root, &state, &fetch, &spawn, true);
    *release.borrow_mut() = "0.2.0".into();
    *view.borrow_mut() = "printf '\"0.2.0\"'".into();
    *uninstall.borrow_mut() = "exit 0".into();
    let (res, out, err) = run_update(&opts);
    assert_eq!(res.exit_code, 0, "{err}");
    assert!(res.cli_updated);
    assert!(out.contains("Updated pdd 0.2.0 -> 0.2.0"), "{out}");
    let seen = calls.take();
    let actions: Vec<&str> = seen.iter().map(|c| c.1[0].as_str()).collect();
    assert_eq!(actions, ["view", "uninstall", "install"]);
    assert_eq!(
        seen[1].1,
        [
            "uninstall",
            "-g",
            "--ignore-scripts",
            "--no-audit",
            "--no-fund",
            "pdd"
        ]
    );
    assert_eq!(
        seen[2].1.last().map(String::as_str),
        Some("@promptdriven/pdd@0.2.0")
    );
    for (cmd, args, child_env) in &seen {
        assert_eq!(cmd, &npm_bin);
        assert!(!args.iter().any(|a| a == "--prefix"));
        for key in VOLTA_DIRTY_KEYS {
            assert!(!child_env.contains_key(key), "{key}");
        }
        assert_eq!(child_env.get("VOLTA_HOME"), Some(&s(&volta_home)));
    }
}

// test/volta-update-3628.test.mjs (resolveInstalledBinEntry) and test/install-kind-3734.formal.test.mjs.
#[test]
fn bin_entries_stay_inside_the_package_and_hostile_specs_are_quoted() {
    let (_tmp, root) = temp_root();
    let pkg = root.join("pkg");
    let evil = root.join("evil.mjs");
    write(&evil, "#!/usr/bin/env node\n");
    fs::create_dir_all(pkg.join("bin")).unwrap();
    for bin in ["../evil.mjs", &s(&evil)] {
        write_pkg_json(&pkg, "@promptdriven/pdd", "0.1.50", bin);
        assert_eq!(resolve_installed_bin_entry(&pkg), None, "{bin}");
    }
    write_pkg_json(&pkg, "@promptdriven/pdd", "0.1.50", "bin/pdd.mjs");
    symlink(&evil, pkg.join("bin/pdd.mjs")).unwrap();
    assert_eq!(resolve_installed_bin_entry(&pkg), None);
    fs::remove_file(pkg.join("bin/pdd.mjs")).unwrap();
    write(&pkg.join("bin/pdd.mjs"), "#!/usr/bin/env node\n");
    assert_eq!(
        resolve_installed_bin_entry(&pkg),
        Some(pkg.join("bin/pdd.mjs"))
    );

    let volta = InstallClassification {
        kind: "volta".to_string(),
        prefix: Some("/v".into()),
        volta_home: Some("/v".into()),
        npm_bin: Some("/v/bin/npm".into()),
        package_name: None,
        is_legacy_unscoped: false,
        real_package_root: None,
        hint: None,
    };
    let reg = npm_command_for_install(
        &volta,
        "install",
        "@promptdriven/pdd@latest",
        &BTreeMap::new(),
    );
    assert_eq!(reg.command, "/v/bin/npm");
    assert!(reg.args.iter().any(|a| a == "--ignore-scripts"));
    assert!(!reg
        .args
        .iter()
        .any(|a| a == "--prefix" || a.starts_with("--allow-git")));
    for hostile in [
        "github:promptdriven/pdd#v1 --evil",
        "--registry=github:promptdriven/pdd#v1",
        "github:promptdriven/pdd#v1$(id)",
        "github:promptdriven/pdd#v1\nrm -rf /",
    ] {
        let cmd = npm_command_for_install(&volta, "install", hostile, &BTreeMap::new());
        assert!(
            !cmd.args.iter().any(|a| a.starts_with("--allow-git")),
            "{hostile:?}"
        );
        let shown = format_npm_install_command(&volta, hostile);
        assert!(shown.contains("--ignore-scripts '"), "{shown}");
        assert!(!shown.contains("--allow-git"), "{shown}");
    }
}

// test/cli-update.test.mjs: delegated `setup --update`, the --upgrade fallback, cache clearing,
// failure reporting, and the checkout refusal (with test/cli-ux-polish.test.mjs path shortening).
#[test]
fn npm_update_delegates_setup_falls_back_to_upgrade_and_reports_failures() {
    let (_tmp, root) = temp_root();
    let pkg = root.join("global/lib/node_modules/@promptdriven/pdd");
    make_exec(&pkg.join("bin/pdd"), "#!/bin/sh\nexit 0\n");
    write_pkg_json(&pkg, "@promptdriven/pdd", "0.1.50", "bin/pdd");
    write_platform_package(&pkg, "0.1.50");
    let state = root.join("state");
    let env = env_of(&[("HOME", &s(&root)), ("PDD_STATE_DIR", &s(&state))]);
    let cache = state.join("release-check.json");
    let fetch = |_: &str| -> Result<Value, String> { Ok(json!([{"tag_name": "v0.1.50"}])) };
    let setup_replies = RefCell::new(VecDeque::<String>::new());
    let flags = RefCell::new(Vec::<String>::new());
    let spawn = |_: &str, args: &[String], cwd: &Path, _: &BTreeMap<String, String>, _: u64| {
        if args[0] != "setup" {
            return sh("printf '\"0.1.50\"'", cwd);
        }
        flags.borrow_mut().push(args[1].clone());
        let reply = setup_replies.borrow_mut().pop_front().unwrap();
        sh(&reply.replace("FLAG", &args[1]), cwd)
    };
    let opts = update_opts(&env, &pkg, &root, &state, &fetch, &spawn, false);

    // An older target rejects both flags: pdd syncs the skills itself and succeeds.
    let marked = root.join(".agents/skills/pdd");
    setup_skills(&SetupSkillsOptions {
        package_root: None,
        cwd: &root,
        home: &root,
        claude_config_dir: None,
        codex_home: None,
        skills_dir: Some(&s(&root.join(".agents/skills"))),
        env: &BTreeMap::new(),
    })
    .unwrap();
    write(
        &marked.join(".pdd-skill.json"),
        &json!({"package": "pdd", "version": "0.1.12", "digest": "old"}).to_string(),
    );
    write(&cache, "{}");
    let unknown = "echo 'Unknown option \"FLAG\". Run pdd setup --help.' >&2; exit 2";
    *setup_replies.borrow_mut() = [unknown, unknown].map(String::from).into();
    let (res, out, err) = run_update(&opts);
    assert_eq!(res.exit_code, 0, "{err}");
    assert_eq!(flags.take(), ["--update", "--upgrade"]);
    assert_eq!(
        read_json(&marked.join(".pdd-skill.json"))["version"],
        "0.1.50"
    );
    assert!(out.contains("already up to date"), "{out}");
    assert!(!cache.exists(), "pdd update clears the release check cache");

    // A failing delegated setup makes the update fail and shows its error.
    // Use an isolated prefix so `<prefix>/.pdd-update.lock` is never reused across phases.
    let pkg_fail = root.join("global-fail/lib/node_modules/@promptdriven/pdd");
    make_exec(&pkg_fail.join("bin/pdd"), "#!/bin/sh\nexit 0\n");
    write_pkg_json(&pkg_fail, "@promptdriven/pdd", "0.1.50", "bin/pdd");
    write_platform_package(&pkg_fail, "0.1.50");
    let opts_fail = update_opts(&env, &pkg_fail, &root, &state, &fetch, &spawn, false);
    *setup_replies.borrow_mut() =
        ["echo 'skills folder is read-only' >&2; exit 1".to_string()].into();
    let (res, _, err) = run_update(&opts_fail);
    assert_eq!(res.exit_code, 1);
    assert!(err.contains("skills folder is read-only"), "{err}");
    assert_eq!(flags.take(), ["--update"]);

    // A Git checkout is never updated; the message shortens the home path.
    let checkout = root.join("dev/pdd");
    fs::create_dir_all(checkout.join(".git")).unwrap();
    let opts = update_opts(&env, &checkout, &root, &state, &fetch, &spawn, true);
    let (res, _, err) = run_update(&opts);
    assert_eq!(res.exit_code, 1);
    assert!(
        err.contains("(~/dev/pdd)") && err.contains("git pull && npm install"),
        "{err}"
    );
    assert!(!err.contains(&s(&root)), "{err}");
}

// test/cli-ux-polish.test.mjs: home path shortening.
#[test]
fn shorten_home_path_only_shortens_paths_inside_home() {
    for (path, home, want) in [
        ("/Users/alice", "/Users/alice", "~"),
        (
            "/Users/alice/.codex/config.toml",
            "/Users/alice",
            "~/.codex/config.toml",
        ),
        ("/Users/alice2/file", "/Users/alice", "/Users/alice2/file"),
        ("/etc/hosts", "/", "/etc/hosts"),
        ("/tmp/a", "", "/tmp/a"),
        ("", "/Users/alice", ""),
    ] {
        assert_eq!(
            shorten_home_path(path, Some(home)),
            want,
            "{path} in {home}"
        );
    }
}

fn skills_opts<'a>(
    cwd: &'a Path,
    home: &'a Path,
    claude: Option<&'a Path>,
    codex: Option<&'a Path>,
    env: &'a BTreeMap<String, String>,
) -> SetupSkillsOptions<'a> {
    SetupSkillsOptions {
        package_root: None,
        cwd,
        home,
        claude_config_dir: claude,
        codex_home: codex,
        skills_dir: None,
        env,
    }
}

fn marker(dir: &Path) -> Value {
    read_json(&dir.join(".pdd-skill.json"))
}

fn set_marker(dir: &Path, version: &str, digest: Option<&str>) {
    let mut m = marker(dir);
    m["version"] = json!(version);
    if let Some(d) = digest {
        m["digest"] = json!(d);
    }
    write(&dir.join(".pdd-skill.json"), &m.to_string());
}

fn counts(results: &[pdd_setup::skills::AgentSkillSetupResult]) -> Vec<(String, usize, usize)> {
    results
        .iter()
        .map(|r| (r.agent.clone(), r.installed.len(), r.updated.len()))
        .collect()
}

// test/session-skills.test.mjs INSTALL4.
#[test]
fn setup_skills_updates_only_older_or_changed_copies_that_carry_the_marker() {
    let (_tmp, home) = temp_root();
    write(&home.join(".claude.json"), "{}\n");
    let env = BTreeMap::new();
    let cwd = home.join("none");
    let opts = skills_opts(&cwd, &home, None, None, &env);
    setup_skills(&opts).unwrap();
    let agents = home.join(".agents/skills/pdd");
    let claude = home.join(".claude/skills/pdd");
    let pristine = read(&agents.join("SKILL.md"));

    // Older marked copy updates and loses stale files; a newer marked copy is never downgraded.
    write(&agents.join("references/old.md"), "stale\n");
    set_marker(&agents, "0.0.1", None);
    write(&claude.join("SKILL.md"), "newer\n");
    set_marker(&claude, "99.0.0", None);
    let r1 = setup_skills(&opts).unwrap();
    assert_eq!(
        counts(&r1),
        [("Codex".into(), 0, 1), ("Claude".into(), 0, 0)]
    );
    assert!(!agents.join("references/old.md").exists());
    assert_eq!(marker(&agents)["version"], BUNDLED_VERSION);
    assert_eq!(read(&claude.join("SKILL.md")), "newer\n");

    // Same version with another digest updates; an unmarked personal folder is kept.
    write(&agents.join("SKILL.md"), "edited\n");
    set_marker(&agents, BUNDLED_VERSION, Some("other"));
    fs::remove_dir_all(&claude).unwrap();
    write(&claude.join("SKILL.md"), "mine\n");
    let r2 = setup_skills(&opts).unwrap();
    assert_eq!(
        counts(&r2),
        [("Codex".into(), 0, 1), ("Claude".into(), 0, 0)]
    );
    assert_eq!(read(&agents.join("SKILL.md")), pristine);
    assert_eq!(read(&claude.join("SKILL.md")), "mine\n");

    // A missing copy installs; a symlinked folder is never written through.
    fs::remove_dir_all(&agents).unwrap();
    fs::remove_dir_all(&claude).unwrap();
    let own = home.join("own-skill");
    write(&own.join("SKILL.md"), "linked\n");
    symlink(&own, &claude).unwrap();
    let r3 = setup_skills(&opts).unwrap();
    assert_eq!(
        counts(&r3),
        [("Codex".into(), 1, 0), ("Claude".into(), 0, 0)]
    );
    assert_eq!(read(&agents.join("SKILL.md")), pristine);
    assert_eq!(read(&own.join("SKILL.md")), "linked\n");

    // INSTALL9: in an unmarked copy the `pdd-skills:` line decides; a newer line is kept.
    fs::remove_file(agents.join(".pdd-skill.json")).unwrap();
    let with_line = |v: &str| {
        let re = regex::Regex::new(r"(?m)^(\s*pdd-skills:).*$").unwrap();
        re.replace(&pristine, format!("${{1}} {v}")).into_owned()
    };
    write(&agents.join("SKILL.md"), &with_line("99.0.0"));
    setup_skills(&opts).unwrap();
    assert!(read(&agents.join("SKILL.md")).contains("pdd-skills: 99.0.0"));
    write(&agents.join("SKILL.md"), &with_line("0.1.8"));
    let r4 = setup_skills(&opts).unwrap();
    assert_eq!(r4[0].updated.len(), 1);
    assert_eq!(marker(&agents)["version"], BUNDLED_VERSION);
}

// test/session-skills.test.mjs INSTALL3: project copies never block the user install, and an
// installed Claude Code plugin replaces the Claude copy.
#[test]
fn claude_plugin_replaces_the_claude_copy_and_project_copies_do_not_block_setup() {
    let (_tmp, root) = temp_root();
    let home = root.join("home");
    let project = root.join("project");
    let env = BTreeMap::new();
    setup_skills(&SetupSkillsOptions {
        skills_dir: Some(&s(&project.join(".agents/skills"))),
        ..skills_opts(&project, &home, None, None, &env)
    })
    .unwrap();
    fs::remove_file(project.join(".agents/skills/pdd/.pdd-skill.json")).unwrap();
    let plugins = home.join(".claude/plugins/installed_plugins.json");
    write(
        &plugins,
        &json!({"version": 2, "plugins": {"pdd@promptdriven": [{"scope": "user", "installPath": "/plugins/pdd"}]}}).to_string(),
    );
    let results = setup_skills(&skills_opts(&project, &home, None, None, &env)).unwrap();
    assert!(home.join(".agents/skills/pdd/SKILL.md").is_file());
    assert!(!home.join(".claude/skills/pdd").exists());
    assert!(results[1].plugin_managed);
    assert_eq!(results[1].found.as_deref(), Some(Path::new("/plugins/pdd")));
    assert!(!project.join(".agents/skills/pdd/.pdd-skill.json").exists());
    assert!(!home.join(".gemini").exists());

    // A plugin from a marketplace that is only named "pdd" is not the PDD plugin.
    write(
        &plugins,
        &json!({"version": 2, "plugins": {"unrelated-tool@pdd": [{"installPath": "/plugins/x"}]}})
            .to_string(),
    );
    assert_eq!(
        pdd_setup::skills::has_claude_plugin_install(&home, None),
        None
    );

    let rows = find_skills(None, &project, &home, None, None).unwrap();
    assert!(rows.iter().any(|r| r.scope.as_deref() == Some("project")
        && r.found.as_deref() == Some(project.join(".agents/skills").as_path())));
}

fn retired(parent: &Path, name: &str, marker_text: Option<&str>) -> PathBuf {
    let dir = parent.join(name);
    write(
        &dir.join("SKILL.md"),
        &format!("---\nname: {name}\n---\nClaim the issue.\n"),
    );
    write(&dir.join("steps/handoff.md"), "Merge it.\n");
    if let Some(m) = marker_text {
        write(&dir.join(".pdd-skill.json"), m);
    }
    dir
}

// test/session-skills.test.mjs INSTALL12.
#[test]
fn setup_skills_removes_only_pdd_owned_retired_copies() {
    let (_tmp, root) = temp_root();
    let home = root.join("home");
    let project = root.join("project");
    fs::create_dir_all(&project).unwrap();
    let env = BTreeMap::new();
    let opts = skills_opts(&project, &home, None, None, &env);
    let agents = home.join(".agents/skills");
    let claude = home.join(".claude/skills");
    let old = r#"{"package":"pdd","version":"0.1.28","digest":"old"}"#;
    let gone = [
        retired(&agents, "pdd-check", Some("not json")),
        retired(
            &agents,
            "pdd-feature",
            Some(r#"{"package":"pdd","version":"0.1.40"}"#),
        ),
        retired(&agents, "pdd-graph", Some(old)),
        retired(
            &claude,
            "pdd-setup",
            Some(r#"{"package":"pdd","version":"99.0.0"}"#),
        ),
    ];
    let unmarked = retired(&agents, "pdd-merge", None);
    let linked = retired(&home, "linked-graph", Some(old));
    symlink(&linked, claude.join("pdd-graph")).unwrap();
    let project_copy = retired(&project.join(".claude/skills"), "pdd-check", Some(old));

    let results = setup_skills(&opts).unwrap();
    let removed: Vec<Vec<PathBuf>> = results.iter().map(|r| r.removed.clone()).collect();
    assert_eq!(removed, [gone[..3].to_vec(), gone[3..].to_vec()]);
    assert!(gone.iter().all(|g| !g.exists()));
    assert!(unmarked.join("SKILL.md").is_file());
    assert_eq!(
        read(&claude.join("pdd-graph/steps/handoff.md")),
        "Merge it.\n"
    );
    assert!(linked.join(".pdd-skill.json").is_file());
    assert!(project_copy.join(".pdd-skill.json").is_file());
    for skill in ["pdd", "autopilot"] {
        assert!(agents.join(skill).join("SKILL.md").is_file(), "{skill}");
        assert!(claude.join(skill).join("SKILL.md").is_file(), "{skill}");
    }
    assert!(!agents.join("pdd-autopilot").exists());
    assert!(!claude.join("pdd-autopilot").exists());

    // Discovery reports the project copy as a stranded retired skill.
    let rows = find_skills(None, &project, &home, None, None).unwrap();
    let row = rows
        .iter()
        .find(|r| r.root.as_deref() == Some(project.join(".claude/skills").as_path()))
        .expect("project retired row");
    assert_eq!(row.scope.as_deref(), Some("project"));
    assert!(row.found.is_none());
    assert_eq!(row.retired_skills.len(), 1);
    assert_eq!(row.retired_skills[0].name, "pdd-check");
    assert_eq!(row.retired_skills[0].version.as_deref(), Some("0.1.28"));

    // A second run changes nothing.
    for r in setup_skills(&opts).unwrap() {
        assert!(r.removed.is_empty() && r.installed.is_empty() && r.updated.is_empty());
    }
}

// test/session-skills.test.mjs INSTALL5 and INSTALL14.
#[test]
fn setup_skills_follows_claude_config_dir_and_updates_marked_codex_folders_only() {
    let (_tmp, root) = temp_root();
    let home = root.join("home");
    let config = root.join("claude config");
    let custom_codex = root.join("custom-codex");
    fs::create_dir_all(&home).unwrap();
    let env = BTreeMap::new();
    let opts = skills_opts(&root, &home, Some(&config), Some(&custom_codex), &env);

    let first = setup_skills(&opts).unwrap();
    assert_eq!(first[1].root, config.join("skills"));
    assert!(config.join("skills/pdd/SKILL.md").is_file());
    assert!(!home.join(".claude").exists());
    assert!(!home.join(".codex/skills").exists() && !custom_codex.join("skills").exists());

    let codex_skills = home.join(".codex/skills");
    let custom_skills = custom_codex.join("skills");
    for folder in [&codex_skills, &custom_skills] {
        let copy = folder.join("pdd");
        setup_skills(&SetupSkillsOptions {
            skills_dir: Some(&s(folder)),
            ..opts.clone()
        })
        .unwrap();
        set_marker(&copy, "0.1.12", Some("old"));
    }
    let marked_retired = [
        retired(
            &codex_skills,
            "pdd-graph",
            Some(r#"{"package":"pdd","version":"0.1.12"}"#),
        ),
        retired(
            &codex_skills,
            "pdd-feature",
            Some(r#"{"package":"pdd","version":"0.1.12"}"#),
        ),
    ];
    write(
        &codex_skills.join("pdd-check/SKILL.md"),
        "user unmarked retired skill\n",
    );
    write(
        &codex_skills.join("finish-pr/SKILL.md"),
        "custom user skill\n",
    );
    let linked = root.join("linked-merge");
    write(&linked.join("SKILL.md"), "linked retired skill\n");
    symlink(&linked, codex_skills.join("pdd-merge")).unwrap();

    setup_skills(&opts).unwrap();
    for folder in [&codex_skills, &custom_skills] {
        assert_eq!(
            marker(&folder.join("pdd"))["version"],
            BUNDLED_VERSION,
            "{}",
            folder.display()
        );
    }
    assert!(marked_retired.iter().all(|p| !p.exists()));
    assert_eq!(
        read(&codex_skills.join("pdd-check/SKILL.md")),
        "user unmarked retired skill\n"
    );
    assert_eq!(
        read(&codex_skills.join("finish-pr/SKILL.md")),
        "custom user skill\n"
    );
    assert_eq!(
        read(&codex_skills.join("pdd-merge/SKILL.md")),
        "linked retired skill\n"
    );
}

// test/session-skills.test.mjs INSTALL16.
#[test]
fn skill_sync_removes_versioned_retired_copies_but_keeps_custom_and_checkout_links() {
    let (_tmp, root) = temp_root();
    let home = root.join("home");
    let agents = home.join(".agents/skills");
    let claude = home.join(".claude/skills");
    let agy = home.join(".gemini/config/skills");
    fs::create_dir_all(&claude).unwrap();
    for name in ["pdd-bug", "pdd-feature", "pdd-prompting"] {
        for dir in [&agents, &agy] {
            write(
                &dir.join(name).join("SKILL.md"),
                &format!("---\nname: {name}\nmetadata:\n  pdd-skills: 0.1.39\n---\nOld skill.\n"),
            );
        }
        symlink(format!("../../.agents/skills/{name}"), claude.join(name)).unwrap();
    }
    symlink("../../.agents/skills/pdd-graph", claude.join("pdd-graph")).unwrap();
    write(&agents.join("finish-pr/SKILL.md"), "non-pdd finish-pr\n");
    write(
        &agents.join("pdd-merge/SKILL.md"),
        "---\nname: pdd-merge\n---\nCustom\n",
    );
    let dev = root.join("dev-pdd");
    fs::create_dir_all(dev.join(".git")).unwrap();
    write(
        &dev.join("skills/pdd-setup/SKILL.md"),
        "---\nname: pdd-setup\nmetadata:\n  pdd-skills: 0.1.39\n---\nDev checkout\n",
    );
    symlink(dev.join("skills/pdd-setup"), agents.join("pdd-setup")).unwrap();

    // Discovery names the stranded retired skills in each folder.
    let rows = find_skills(None, &root, &home, None, None).unwrap();
    let retired_in = |dir: &Path| -> Vec<String> {
        rows.iter()
            .filter(|r| r.found.as_deref().or(r.root.as_deref()) == Some(dir))
            .flat_map(|r| r.retired_skills.iter().map(|e| e.name.clone()))
            .collect()
    };
    assert_eq!(
        retired_in(&agents),
        ["pdd-prompting", "pdd-bug", "pdd-feature"]
    );
    assert!(retired_in(&claude).contains(&"pdd-graph".to_string()));
    assert!(!retired_in(&agents).contains(&"pdd-setup".to_string()));

    let state = root.join("state");
    let env = env_of(&[("HOME", &s(&home))]);
    let outcome = sync_owned_user_skills(&SyncSkillsOptions {
        package_root: None,
        home: &home,
        claude_config_dir: None,
        codex_home: None,
        state_root: Some(&state),
        env: &env,
        force: true,
    });
    assert!(outcome.errors.is_empty(), "{:?}", outcome.errors);
    for dir in [&agents, &claude, &agy] {
        assert!(outcome.updated.contains(dir), "{}", dir.display());
        assert_eq!(marker(&dir.join("pdd"))["version"], BUNDLED_VERSION);
        for name in ["pdd-bug", "pdd-feature", "pdd-prompting", "pdd-graph"] {
            assert!(
                fs::symlink_metadata(dir.join(name)).is_err(),
                "{}/{name}",
                dir.display()
            );
        }
    }
    assert_eq!(
        read(&agents.join("finish-pr/SKILL.md")),
        "non-pdd finish-pr\n"
    );
    assert!(read(&agents.join("pdd-merge/SKILL.md")).contains("Custom"));
    assert!(fs::symlink_metadata(agents.join("pdd-setup"))
        .unwrap()
        .file_type()
        .is_symlink());
    assert_eq!(
        read_json(&state.join("skills-sync.json"))["version"],
        BUNDLED_VERSION
    );
}

/// Answers for a `[y/N/d]` prompt; `hook(n)` runs before the n-th answer is read.
struct Answers<'a> {
    lines: VecDeque<String>,
    buf: Vec<u8>,
    pos: usize,
    reads: usize,
    hook: Box<dyn FnMut(usize) + 'a>,
}

impl<'a> Answers<'a> {
    fn new(lines: &[&str], hook: impl FnMut(usize) + 'a) -> Self {
        Self {
            lines: lines.iter().map(|l| format!("{l}\n")).collect(),
            buf: Vec::new(),
            pos: 0,
            reads: 0,
            hook: Box::new(hook),
        }
    }
}

impl Read for Answers<'_> {
    fn read(&mut self, out: &mut [u8]) -> std::io::Result<usize> {
        let n = {
            let avail = self.fill_buf()?;
            let n = avail.len().min(out.len());
            out[..n].copy_from_slice(&avail[..n]);
            n
        };
        self.consume(n);
        Ok(n)
    }
}

impl BufRead for Answers<'_> {
    fn fill_buf(&mut self) -> std::io::Result<&[u8]> {
        if self.pos >= self.buf.len() {
            self.buf.clear();
            self.pos = 0;
            if let Some(line) = self.lines.pop_front() {
                (self.hook)(self.reads);
                self.reads += 1;
                self.buf = line.into_bytes();
            }
        }
        Ok(&self.buf[self.pos..])
    }
    fn consume(&mut self, n: usize) {
        self.pos += n;
    }
}

const PDD_CMD: &str = "/opt/my pdd/bin/pdd";

struct McpHome {
    _tmp: tempfile::TempDir,
    home: PathBuf,
    env: BTreeMap<String, String>,
    files: [PathBuf; 3],
}

/// HOME with custom CODEX_HOME and CLAUDE_CONFIG_DIR, and Antigravity installed.
fn mcp_home() -> McpHome {
    let (tmp, home) = temp_root();
    let codex = home.join("custom-codex");
    let claude = home.join("custom-claude");
    for dir in [
        &codex,
        &claude,
        &home.join(".gemini/antigravity-cli"),
        &home.join(".gemini/config"),
    ] {
        fs::create_dir_all(dir).unwrap();
    }
    let env = env_of(&[
        ("HOME", &s(&home)),
        ("PATH", ""),
        ("CODEX_HOME", &s(&codex)),
        ("CLAUDE_CONFIG_DIR", &s(&claude)),
    ]);
    let files = [
        codex.join("config.toml"),
        claude.join(".claude.json"),
        home.join(".gemini/config/mcp_config.json"),
    ];
    McpHome {
        _tmp: tmp,
        home,
        env,
        files,
    }
}

fn run_mcp(
    env: &BTreeMap<String, String>,
    stdin: impl BufRead,
    interactive: bool,
    yes: bool,
    update_only: bool,
) -> (i32, String, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = setup_agent_mcp(
        &SetupMcpOptions {
            env,
            pdd_command: PDD_CMD.to_string(),
            pdd_args: vec!["mcp".to_string()],
            interactive,
            yes,
            update_only,
        },
        stdin,
        &mut out,
        &mut err,
    );
    (
        code,
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    )
}

fn toml_of(path: &Path) -> Value {
    parse_toml_to_json(&read(path)).unwrap()
}

struct HostFixture {
    _tmp: tempfile::TempDir,
    root: PathBuf,
    home: PathBuf,
    pkg: PathBuf,
    current: PathBuf,
}

/// The running pdd: a user npm prefix whose bin/pdd links to the package entry.
fn host_fixture() -> HostFixture {
    let (tmp, root) = temp_root();
    let home = root.join("home");
    fs::create_dir_all(&home).unwrap();
    let pkg = root.join("npm-global/lib/node_modules/@promptdriven/pdd");
    make_exec(&pkg.join("bin/pdd.mjs"), "#!/usr/bin/env node\n");
    write_pkg_json(&pkg, "@promptdriven/pdd", "0.1.57", "bin/pdd.mjs");
    let current = root.join("npm-global/bin/pdd");
    fs::create_dir_all(current.parent().unwrap()).unwrap();
    symlink(pkg.join("bin/pdd.mjs"), &current).unwrap();
    HostFixture {
        _tmp: tmp,
        root,
        home,
        pkg,
        current,
    }
}

fn diag_opts<'a>(
    f: &'a HostFixture,
    env: &'a BTreeMap<String, String>,
    shells: Option<&'a [String]>,
    spawn: Option<ProbeSpawnFn<'a>>,
    timeout: u64,
) -> DiagnoseHostOptions<'a> {
    DiagnoseHostOptions {
        package_root: Some(&f.pkg),
        current_bin: Some(&f.current),
        cwd: &f.root,
        env,
        home: Some(&f.home),
        check_login_shells: shells.is_some(),
        probe_timeout_ms: Some(timeout),
        max_version_dirs: None,
        max_probes: None,
        system_roots: Some(&[]),
        login_shells: Some(shells.unwrap_or(&[])),
        uid_override: Some(None),
        spawn_override: spawn,
    }
}
