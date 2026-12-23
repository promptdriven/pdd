//! Tests for 0.1.57 setup/doctor parity: PR #3745 (0-byte/BOM MCP JSON, unexposed uv/pipx
//! venvs, static dist-info METADATA version reads) and PR #3786 / #3734 (npm 12+ --allow-git=root).

use pdd_infra::subprocess::{run_direct_command, ExecResult};
use pdd_setup::doctor::{collect_doctor_report, DoctorOptions};
use pdd_setup::install::kind::{
    format_npm_install_command, npm_command_for_install, InstallClassification,
};
use pdd_setup::install::path_diag::{diagnose_host_installs, DiagnoseHostOptions};
use pdd_setup::{run_setup, RunSetupOptions};
use std::collections::BTreeMap;
use std::fs;
use std::io::Cursor;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use tempfile::tempdir;

fn make_exec(path: &Path, body: &str) {
    if let Some(p) = path.parent() {
        fs::create_dir_all(p).unwrap();
    }
    fs::write(path, body).unwrap();
    // Windows has no executable bit; the fixtures are only read, never executed.
    #[cfg(unix)]
    {
        let mut perms = fs::metadata(path).unwrap().permissions();
        perms.set_mode(0o755);
        fs::set_permissions(path, perms).unwrap();
    }
}

/// Create a symlink for a fixture. Returns `false` when the platform refuses
/// because the process lacks the privilege (Windows without Developer Mode or
/// administrator rights), so the caller skips only the fixture that needs it.
/// Any other error is a fixture bug and panics.
fn symlink_fixture(case: &str, target: &Path, link: &Path) -> bool {
    match platform_symlink(target, link) {
        Ok(()) => true,
        Err(err) if symlink_privilege_refused(&err) => {
            // One pre-formatted write keeps the reason readable when test threads run in parallel.
            let message = format!(
                "SKIP [{case}]: no symlink privilege, fixture case not exercised: {} -> {} ({err}). \
                 Enable Windows Developer Mode or run as administrator to run it.",
                link.display(),
                target.display()
            );
            eprintln!("{message}");
            false
        }
        Err(err) => panic!(
            "failed to create symlink {} -> {}: {err}",
            link.display(),
            target.display()
        ),
    }
}

#[cfg(unix)]
fn platform_symlink(target: &Path, link: &Path) -> std::io::Result<()> {
    std::os::unix::fs::symlink(target, link)
}

#[cfg(windows)]
fn platform_symlink(target: &Path, link: &Path) -> std::io::Result<()> {
    std::os::windows::fs::symlink_file(target, link)
}

#[cfg(unix)]
fn symlink_privilege_refused(_err: &std::io::Error) -> bool {
    false
}

#[cfg(windows)]
fn symlink_privilege_refused(err: &std::io::Error) -> bool {
    // ERROR_PRIVILEGE_NOT_HELD: Developer Mode is off and the process is not elevated.
    err.raw_os_error() == Some(1314)
}

#[test]
fn pr_3745_empty_and_bom_mcp_configs_warn_and_heal_cleanly() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let cwd = dir.path().join("repo");
    fs::create_dir_all(home.join(".gemini/config")).unwrap();
    fs::create_dir_all(&cwd).unwrap();

    // 0-byte JSON (Antigravity), BOM + whitespace JSON (Gemini CLI), valid empty JSON (Claude Code)
    fs::write(home.join(".gemini/config/mcp_config.json"), "").unwrap();
    fs::write(home.join(".gemini/settings.json"), "\u{feff}  \n\t ").unwrap();
    fs::write(home.join(".claude.json"), "{}\n").unwrap();

    let pkg_root = dir.path().join("pkg");
    let bin_dir = dir.path().join("bin");
    fs::create_dir_all(pkg_root.join("bin")).unwrap();
    fs::write(
        pkg_root.join("package.json"),
        r#"{"name":"@promptdriven/pdd","version":"0.1.57","bin":{"pdd":"bin/pdd.mjs"}}"#,
    )
    .unwrap();
    let current_bin = bin_dir.join("pdd");
    make_exec(&pkg_root.join("bin/pdd.mjs"), "#!/usr/bin/env node\n");
    fs::create_dir_all(&bin_dir).unwrap();
    if !symlink_fixture(
        "pr_3745_empty_and_bom_mcp_configs_warn_and_heal_cleanly",
        &pkg_root.join("bin/pdd.mjs"),
        &current_bin,
    ) {
        return;
    }

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PATH".to_string(),
        format!("{}:/usr/bin:/bin", bin_dir.display()),
    );
    env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());

    let report = collect_doctor_report(&DoctorOptions {
        package_root: Some(&pkg_root),
        current_bin: Some(&current_bin),
        cwd: &cwd,
        env: &env,
        home: Some(&home),
        json: true,
        check_login_shells: false,
        probe_timeout_ms: Some(1_000),
        node_version: Some("v22.20.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(Some(1000)),
        spawn_override: None,
    });

    let agy = report
        .checks
        .mcp
        .agents
        .iter()
        .find(|a| a.name == "Antigravity")
        .expect("Antigravity agent entry");
    assert_eq!(agy.status, "empty");
    assert_eq!(agy.remediation.as_deref(), Some("pdd setup --yes"));
    assert_eq!(
        agy.detail.as_deref(),
        Some("empty JSON file (PDD MCP not registered)")
    );

    let gem = report
        .checks
        .mcp
        .agents
        .iter()
        .find(|a| a.name == "Gemini CLI")
        .expect("Gemini CLI agent entry");
    assert_eq!(gem.status, "empty");
    assert_eq!(gem.remediation.as_deref(), Some("pdd setup --yes"));

    let empty_findings: Vec<_> = report
        .findings
        .iter()
        .filter(|f| f.code == "mcp-empty")
        .collect();
    assert_eq!(empty_findings.len(), 2);
    for finding in &empty_findings {
        assert_eq!(finding.severity, "warn");
        assert_eq!(finding.remediation.as_deref(), Some("pdd setup --yes"));
    }
    assert!(
        !report
            .remediations
            .iter()
            .any(|r| r.contains("Fix or remove empty")),
        "unexpected legacy remediation: {:?}",
        report.remediations
    );

    // `pdd setup --yes` repairs 0-byte & BOM-only JSON files cleanly
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let code = run_setup(
        &RunSetupOptions {
            package_root: Some(&pkg_root),
            current_bin: Some(&current_bin),
            cwd: &cwd,
            env: &env,
            yes: true,
            update: false,
            interactive: false,
            skills_dir: None,
            skip_host_warnings: true,
            agents: &[],
            prompt_space: false,
        },
        Cursor::new(Vec::<u8>::new()),
        &mut stdout,
        &mut stderr,
    );
    assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&stderr));

    // UTF-8 BOM-prefixed valid JSON parses cleanly as ok
    let agy_path = home.join(".gemini/config/mcp_config.json");
    let repaired = fs::read_to_string(&agy_path).unwrap();
    fs::write(&agy_path, format!("\u{feff}{repaired}")).unwrap();

    let after = collect_doctor_report(&DoctorOptions {
        package_root: Some(&pkg_root),
        current_bin: Some(&current_bin),
        cwd: &cwd,
        env: &env,
        home: Some(&home),
        json: true,
        check_login_shells: false,
        probe_timeout_ms: Some(1_000),
        node_version: Some("v22.20.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(Some(1000)),
        spawn_override: None,
    });
    let agy_after = after
        .checks
        .mcp
        .agents
        .iter()
        .find(|a| a.name == "Antigravity")
        .unwrap();
    assert_eq!(agy_after.status, "ok");
}

#[test]
fn pr_3745_ignores_unexposed_uv_pipx_and_reads_exposed_metadata_without_spawning() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let home = root.join("home");
    let pkg_root = root.join("npm-global/lib/node_modules/@promptdriven/pdd");
    let current_bin = root.join("npm-global/bin/pdd");
    fs::create_dir_all(pkg_root.join("bin")).unwrap();
    fs::write(
        pkg_root.join("package.json"),
        r#"{"name":"@promptdriven/pdd","version":"0.1.57","bin":{"pdd":"bin/pdd.mjs"}}"#,
    )
    .unwrap();
    make_exec(&pkg_root.join("bin/pdd.mjs"), "#!/usr/bin/env node\n");
    fs::create_dir_all(current_bin.parent().unwrap()).unwrap();
    symlink_fixture(
        "pr_3745_ignores_unexposed_uv_pipx_and_reads_exposed_metadata_without_spawning current_bin",
        &pkg_root.join("bin/pdd.mjs"),
        &current_bin,
    );

    // Create internal uv & pipx venvs (NOT exposed as ~/.local/bin/pdd)
    let uv_venv = home.join(".local/share/uv/tools/pdd-cli");
    let uv_bin = uv_venv.join("bin");
    let uv_dist = uv_venv.join("lib/python3.12/site-packages/pdd_cli-0.0.246.dist-info");
    fs::create_dir_all(&uv_dist).unwrap();
    make_exec(
        &uv_bin.join("pdd"),
        &format!("#!{}/python3\nfrom pdd.cli import cli\n", uv_bin.display()),
    );
    fs::write(
        uv_dist.join("METADATA"),
        "Metadata-Version: 2.3\nName: pdd-cli\nVersion: 0.0.246\n\nBody\n",
    )
    .unwrap();

    let pipx_venv = home.join(".local/pipx/venvs/pdd-cli");
    let pipx_bin = pipx_venv.join("bin");
    make_exec(
        &pipx_bin.join("pdd"),
        &format!(
            "#!{}/python3\nfrom pdd.cli import cli\n",
            pipx_bin.display()
        ),
    );

    let local_bin = home.join(".local/bin");
    make_exec(
        &local_bin.join("pdd-v1"),
        &format!("#!/bin/sh\nexec \"{}/pdd\" \"$@\"\n", uv_bin.display()),
    );

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    let empty_bin = root.join("empty-bin");
    fs::create_dir_all(&empty_bin).unwrap();
    env.insert("PATH".to_string(), empty_bin.to_string_lossy().into_owned());

    let spawns = AtomicUsize::new(0);
    let spawn_fn =
        |_: &str, _: &[String], cwd: &Path, env: &BTreeMap<String, String>, _: u64| -> ExecResult {
            spawns.fetch_add(1, Ordering::SeqCst);
            run_direct_command("true", &[], cwd, env, 1_000)
        };

    let unexposed = diagnose_host_installs(&DiagnoseHostOptions {
        package_root: Some(&pkg_root),
        current_bin: Some(&current_bin),
        cwd: root,
        env: &env,
        home: Some(&home),
        check_login_shells: false,
        probe_timeout_ms: Some(1_000),
        max_version_dirs: None,
        max_probes: None,
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(None),
        spawn_override: Some(&spawn_fn),
    });
    assert!(!unexposed.has_conflict, "{unexposed:?}");
    assert!(unexposed.duplicates.is_empty());
    assert_eq!(spawns.load(Ordering::SeqCst), 0);

    // 1. Exposed via ~/.local/bin/pdd symlink -> reads 0.0.246 from METADATA with 0 spawns
    if symlink_fixture(
        "pr_3745_ignores_unexposed_uv_pipx_and_reads_exposed_metadata_without_spawning local_bin/pdd",
        &uv_bin.join("pdd"),
        &local_bin.join("pdd"),
    ) {
        let exposed_sym = diagnose_host_installs(&DiagnoseHostOptions {
            package_root: Some(&pkg_root),
            current_bin: Some(&current_bin),
            cwd: root,
            env: &env,
            home: Some(&home),
            check_login_shells: false,
            probe_timeout_ms: Some(1_000),
            max_version_dirs: None,
            max_probes: None,
            system_roots: Some(&[]),
            login_shells: Some(&[]),
            uid_override: Some(None),
            spawn_override: Some(&spawn_fn),
        });
        assert!(exposed_sym.has_conflict);
        assert_eq!(exposed_sym.duplicates.len(), 1);
        assert_eq!(exposed_sym.duplicates[0].kind, "pypi");
        assert_eq!(
            exposed_sym.duplicates[0].version.as_deref(),
            Some("0.0.246")
        );
        assert_eq!(
            exposed_sym.duplicates[0].remediation.as_deref(),
            Some("uv tool uninstall pdd-cli")
        );
        assert_eq!(spawns.load(Ordering::SeqCst), 0);
        fs::remove_file(local_bin.join("pdd")).unwrap();
    }

    // 2. Exposed via '''exec' long-path trampoline script in ~/.local/bin/pdd
    make_exec(
        &local_bin.join("pdd"),
        &format!(
            "#!/bin/sh\n'''exec' {}/python3.13t \"$0\" \"$@\"\n' '''\n",
            uv_bin.display()
        ),
    );
    let exposed_exec = diagnose_host_installs(&DiagnoseHostOptions {
        package_root: Some(&pkg_root),
        current_bin: Some(&current_bin),
        cwd: root,
        env: &env,
        home: Some(&home),
        check_login_shells: false,
        probe_timeout_ms: Some(1_000),
        max_version_dirs: None,
        max_probes: None,
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(None),
        spawn_override: Some(&spawn_fn),
    });
    assert!(exposed_exec.has_conflict);
    assert_eq!(exposed_exec.duplicates[0].kind, "pypi");
    assert_eq!(
        exposed_exec.duplicates[0].version.as_deref(),
        Some("0.0.246")
    );
    assert_eq!(
        exposed_exec.duplicates[0].remediation.as_deref(),
        Some("uv tool uninstall pdd-cli")
    );
    assert_eq!(spawns.load(Ordering::SeqCst), 0);
}

#[test]
fn npm_install_command_uses_ignore_scripts_and_quotes_unsafe_specs() {
    let npm_install = InstallClassification {
        kind: "npm-global".to_string(),
        prefix: Some(PathBuf::from("/home/user/.npm-global")),
        volta_home: None,
        npm_bin: None,
        package_name: Some("@promptdriven/pdd".to_string()),
        is_legacy_unscoped: false,
        real_package_root: None,
        hint: None,
    };
    let env = BTreeMap::new();

    let reg_cmd =
        npm_command_for_install(&npm_install, "install", "@promptdriven/pdd@0.1.57", &env);
    assert!(reg_cmd.args.contains(&"--ignore-scripts".to_string()));
    assert!(!reg_cmd.args.contains(&"--allow-git=root".to_string()));
    assert_eq!(
        format_npm_install_command(&npm_install, "@promptdriven/pdd@0.1.57"),
        "npm install -g --prefix '/home/user/.npm-global' --ignore-scripts @promptdriven/pdd@0.1.57"
    );
    assert!(
        format_npm_install_command(&npm_install, "@promptdriven/pdd;rm -rf /")
            .contains("'@promptdriven/pdd;rm -rf /'")
    );
}

// Started by the npm launcher, the running binary sits in the platform package. The npm
// `bin/pdd` on PATH is the same install, not a competing one (nested and hoisted layouts).
#[test]
fn npm_launcher_install_is_not_reported_as_competing_with_itself() {
    for hoisted in [false, true] {
        let dir = tempdir().unwrap();
        let root = dir.path();
        let home = root.join("home");
        fs::create_dir_all(&home).unwrap();
        let modules = root.join("prefix/lib/node_modules/@promptdriven");
        let pkg_root = modules.join("pdd");
        fs::create_dir_all(pkg_root.join("bin")).unwrap();
        fs::write(
            pkg_root.join("package.json"),
            r#"{"name":"@promptdriven/pdd","version":"0.1.65","bin":{"pdd":"bin/pdd.mjs"}}"#,
        )
        .unwrap();
        make_exec(&pkg_root.join("bin/pdd.mjs"), "#!/usr/bin/env node\n");
        let platform = if hoisted {
            modules.join("pdd-linux-x64")
        } else {
            pkg_root.join("node_modules/@promptdriven/pdd-linux-x64")
        };
        let native = platform.join("bin/pdd");
        make_exec(&native, "\x7fELF fake native pdd\n");
        let bin_dir = root.join("prefix/bin");
        fs::create_dir_all(&bin_dir).unwrap();
        if !symlink_fixture(
            &format!(
                "npm_launcher_install_is_not_reported_as_competing_with_itself hoisted={hoisted}"
            ),
            Path::new("../lib/node_modules/@promptdriven/pdd/bin/pdd.mjs"),
            &bin_dir.join("pdd"),
        ) {
            continue;
        }

        let mut env = BTreeMap::new();
        env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
        env.insert("PATH".to_string(), bin_dir.to_string_lossy().into_owned());
        env.insert("PDD_LAUNCHER".to_string(), "npm-native".to_string());
        env.insert(
            "PDD_PACKAGE_ROOT".to_string(),
            pkg_root.to_string_lossy().into_owned(),
        );
        let diag = diagnose_host_installs(&DiagnoseHostOptions {
            package_root: Some(&pkg_root),
            current_bin: Some(&native),
            cwd: root,
            env: &env,
            home: Some(&home),
            check_login_shells: false,
            probe_timeout_ms: Some(1_000),
            max_version_dirs: None,
            max_probes: None,
            system_roots: Some(&[]),
            login_shells: Some(&[]),
            uid_override: Some(None),
            spawn_override: None,
        });
        assert!(!diag.has_conflict, "hoisted={hoisted}: {diag:?}");
        assert!(diag.duplicates.is_empty(), "hoisted={hoisted}: {diag:?}");
        assert!(!diag.shadowed_on_path, "hoisted={hoisted}: {diag:?}");
        assert_eq!(diag.current.kind, "npm-global");
        assert_eq!(diag.current.version.as_deref(), Some("0.1.65"));

        // A cargo-built pdd that only inherited PDD_LAUNCHER from an npm-launched parent stays itself.
        let cargo_pdd = root.join("cargo/bin/pdd");
        make_exec(&cargo_pdd, "\x7fELF fake cargo pdd\n");
        let other = diagnose_host_installs(&DiagnoseHostOptions {
            package_root: Some(&pkg_root),
            current_bin: Some(&cargo_pdd),
            cwd: root,
            env: &env,
            home: Some(&home),
            check_login_shells: false,
            probe_timeout_ms: Some(1_000),
            max_version_dirs: None,
            max_probes: None,
            system_roots: Some(&[]),
            login_shells: Some(&[]),
            uid_override: Some(None),
            spawn_override: None,
        });
        assert!(
            !other.current.path.ends_with("bin/pdd.mjs"),
            "hoisted={hoisted}: {:?}",
            other.current
        );
    }
}

#[test]
fn running_native_binary_reports_its_own_version_without_package_json() {
    // A PyPI wheel runs `site-packages/pdd_cli/_bin/pdd` with PDD_PACKAGE_ROOT=pdd_cli (no package.json).
    let tmp = tempdir().unwrap();
    let pkg_root = tmp.path().join("venv/lib/python3.12/site-packages/pdd_cli");
    fs::create_dir_all(&pkg_root).unwrap();
    let mut env = BTreeMap::new();
    env.insert(
        "HOME".to_string(),
        tmp.path().to_string_lossy().into_owned(),
    );
    env.insert("PATH".to_string(), "/nonexistent".to_string());
    let spawn_fn = |_: &str, _: &[String], cwd: &Path, env: &BTreeMap<String, String>, _: u64| {
        run_direct_command("true", &[], cwd, env, 1_000)
    };
    let diagnose = |bin: &Path| {
        diagnose_host_installs(&DiagnoseHostOptions {
            package_root: Some(&pkg_root),
            current_bin: Some(bin),
            cwd: tmp.path(),
            env: &env,
            home: Some(tmp.path()),
            check_login_shells: false,
            probe_timeout_ms: Some(1_000),
            max_version_dirs: None,
            max_probes: Some(0),
            system_roots: Some(&[]),
            login_shells: Some(&[]),
            uid_override: Some(None),
            spawn_override: Some(&spawn_fn),
        })
        .current
        .version
    };
    let running = std::env::current_exe().unwrap();
    assert_eq!(
        diagnose(&running).as_deref(),
        Some(pdd_setup::skills::BUNDLED_VERSION)
    );
    // Another binary in the same package is not the running one, so its version stays unknown.
    let other = pkg_root.join("_bin/pdd");
    make_exec(&other, "\x7fELF");
    assert_eq!(diagnose(&other), None);
}

#[test]
fn pypi_console_script_is_the_same_install_as_the_wheel_native_binary() {
    let spawn_fn = |_: &str, _: &[String], cwd: &Path, env: &BTreeMap<String, String>, _: u64| {
        run_direct_command("true", &[], cwd, env, 1_000)
    };
    let make_venv = |prefix: &Path| {
        let pkg = prefix.join("lib/python3.12/site-packages/pdd_cli");
        make_exec(&pkg.join("_bin/pdd"), "\x7fELF native pdd");
        let script = format!(
            "#!{}/bin/python3\nfrom pdd_cli.cli import main\n",
            prefix.display()
        );
        make_exec(&prefix.join("bin/pdd"), &script);
        pkg
    };
    // (venv relative to home, folder on PATH that links to `<venv>/bin/pdd`, if any)
    for (venv, link_dir) in [
        ("work/venv", None),
        (".local/share/uv/tools/pdd-cli", Some("uv-bin")),
        (".local/pipx/venvs/pdd-cli", Some(".local/bin")),
    ] {
        let tmp = tempdir().unwrap();
        let home = tmp.path().join("home");
        let prefix = home.join(venv);
        let pkg = make_venv(&prefix);
        let path_dir = match link_dir {
            Some(dir) => {
                let dir = home.join(dir);
                fs::create_dir_all(&dir).unwrap();
                if !symlink_fixture(
                    &format!(
                        "pypi_console_script_is_the_same_install_as_the_wheel_native_binary {venv}"
                    ),
                    &prefix.join("bin/pdd"),
                    &dir.join("pdd"),
                ) {
                    continue;
                }
                dir
            }
            None => prefix.join("bin"),
        };
        let other = tmp.path().join("other-venv");
        make_venv(&other);
        let mut env = BTreeMap::new();
        env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
        let path = format!("{}:{}", path_dir.display(), other.join("bin").display());
        env.insert("PATH".to_string(), path);
        let diag = diagnose_host_installs(&DiagnoseHostOptions {
            package_root: Some(&pkg),
            current_bin: Some(&pkg.join("_bin/pdd")),
            cwd: tmp.path(),
            env: &env,
            home: Some(&home),
            check_login_shells: false,
            probe_timeout_ms: Some(1_000),
            max_version_dirs: None,
            max_probes: Some(0),
            system_roots: Some(&[]),
            login_shells: Some(&[]),
            uid_override: Some(None),
            spawn_override: Some(&spawn_fn),
        });
        let selected = diag.path_selected.as_ref().expect("pdd on PATH");
        assert!(selected.is_current, "{venv}: {diag:?}");
        assert!(!diag.shadowed_on_path, "{venv}: {diag:?}");
        // Another venv's pdd-cli stays a separate install.
        let others: Vec<_> = diag.installs.iter().filter(|i| !i.is_current).collect();
        assert_eq!(others.len(), 1, "{venv}: {diag:?}");
        assert!(
            others[0].path.starts_with(&*other.to_string_lossy()),
            "{diag:?}"
        );
    }
}

#[test]
fn npm_global_setup_and_doctor_agree_on_pdd_mjs_mcp_entrypoint() {
    for with_node_exec_path in [true, false] {
        let tmp = tempdir().unwrap();
        let root = tmp.path();
        let home = root.join("home");
        let prefix = root.join("prefix");
        let node_modules = prefix.join("lib/node_modules/@promptdriven");
        let pkg_root = node_modules.join("pdd");
        let bin_dir = prefix.join("bin");
        let fake_node = bin_dir.join("node");
        fs::create_dir_all(&home).unwrap();
        fs::create_dir_all(home.join(".codex")).unwrap();
        fs::create_dir_all(home.join(".claude")).unwrap();
        fs::write(home.join(".claude.json"), "{}\n").unwrap();
        fs::create_dir_all(home.join(".gemini/antigravity-cli")).unwrap();
        fs::create_dir_all(&bin_dir).unwrap();

        make_exec(&fake_node, "#!/bin/sh\necho v22.16.0\n");
        let pdd_mjs = pkg_root.join("bin/pdd.mjs");
        make_exec(&pdd_mjs, "#!/usr/bin/env node\n");
        fs::write(
            pkg_root.join("package.json"),
            r#"{"name":"@promptdriven/pdd","version":"0.2.0"}"#,
        )
        .unwrap();
        let native_bin = node_modules.join("pdd-linux-arm64/bin/pdd");
        make_exec(&native_bin, "\x7fELF fake native pdd\n");
        symlink(
            "../lib/node_modules/@promptdriven/pdd/bin/pdd.mjs",
            bin_dir.join("pdd"),
        )
        .unwrap();

        let mut env = BTreeMap::new();
        env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
        env.insert("PATH".to_string(), bin_dir.to_string_lossy().into_owned());
        env.insert("PDD_LAUNCHER".to_string(), "npm-native".to_string());
        env.insert(
            "PDD_PACKAGE_ROOT".to_string(),
            pkg_root.to_string_lossy().into_owned(),
        );
        if with_node_exec_path {
            env.insert(
                "PDD_NODE_EXEC_PATH".to_string(),
                fake_node.to_string_lossy().into_owned(),
            );
        }

        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let setup_code = run_setup(
            &RunSetupOptions {
                package_root: Some(&pkg_root),
                current_bin: Some(&native_bin),
                cwd: root,
                env: &env,
                yes: true,
                update: false,
                interactive: false,
                skills_dir: None,
                skip_host_warnings: true,
                agents: &[],
                prompt_space: false,
            },
            Cursor::new(Vec::new()),
            &mut stdout,
            &mut stderr,
        );
        assert_eq!(
            setup_code,
            0,
            "with_node_exec_path={with_node_exec_path} stderr={}",
            String::from_utf8_lossy(&stderr)
        );

        let expected_cmd = if with_node_exec_path {
            fake_node.to_string_lossy().into_owned()
        } else {
            "node".to_string()
        };
        let expected_mjs = pdd_mjs.to_string_lossy().into_owned();

        let claude_json: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(home.join(".claude.json")).unwrap()).unwrap();
        assert_eq!(claude_json["mcpServers"]["pdd"]["command"], expected_cmd);
        assert_eq!(
            claude_json["mcpServers"]["pdd"]["args"],
            serde_json::json!([expected_mjs, "mcp"])
        );

        let codex_toml = fs::read_to_string(home.join(".codex/config.toml")).unwrap();
        assert!(codex_toml.contains(&expected_cmd), "{codex_toml}");
        assert!(codex_toml.contains("bin/pdd.mjs"), "{codex_toml}");
        assert!(
            !codex_toml.contains("pdd-linux-arm64"),
            "must not write internal platform binary into MCP config: {codex_toml}"
        );

        let report = collect_doctor_report(&DoctorOptions {
            package_root: Some(&pkg_root),
            current_bin: Some(&native_bin),
            cwd: root,
            env: &env,
            home: Some(&home),
            json: true,
            check_login_shells: false,
            probe_timeout_ms: Some(1_000),
            node_version: Some("v22.16.0"),
            system_roots: Some(&[]),
            login_shells: Some(&[]),
            uid_override: Some(None),
            spawn_override: None,
        });
        assert_eq!(
            report.checks.mcp.status, "ok",
            "with_node_exec_path={with_node_exec_path}: agents={:?} findings={:?}",
            report.checks.mcp.agents, report.findings
        );
        let mcp_findings: Vec<_> = report
            .findings
            .iter()
            .filter(|f| f.check == "mcp")
            .collect();
        assert!(
            mcp_findings.is_empty(),
            "with_node_exec_path={with_node_exec_path}: expected 0 mcp findings, got {mcp_findings:?}"
        );
        assert!(
            report.checks.mcp.agents.len() >= 3,
            "expected Codex, Claude Code, Antigravity checked: {:?}",
            report.checks.mcp.agents
        );
        assert!(
            report.checks.mcp.agents.iter().all(|a| a.status == "ok"),
            "{:?}",
            report.checks.mcp.agents
        );
    }

    // A standalone cargo binary that merely inherited PDD_LAUNCHER=npm-native still registers itself
    // and passes doctor MCP health cleanly.
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let home = root.join("home");
    let pkg_root = root.join("prefix/lib/node_modules/@promptdriven/pdd");
    let cargo_bin = root.join("cargo/bin/pdd");
    fs::create_dir_all(home.join(".claude")).unwrap();
    fs::write(home.join(".claude.json"), "{}\n").unwrap();
    make_exec(&pkg_root.join("bin/pdd.mjs"), "#!/usr/bin/env node\n");
    make_exec(&cargo_bin, "\x7fELF fake cargo pdd\n");
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PATH".to_string(),
        cargo_bin.parent().unwrap().to_string_lossy().into_owned(),
    );
    env.insert("PDD_LAUNCHER".to_string(), "npm-native".to_string());
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    assert_eq!(
        run_setup(
            &RunSetupOptions {
                package_root: Some(&pkg_root),
                current_bin: Some(&cargo_bin),
                cwd: root,
                env: &env,
                yes: true,
                update: false,
                interactive: false,
                skills_dir: None,
                skip_host_warnings: true,
                agents: &[],
                prompt_space: false,
            },
            Cursor::new(Vec::new()),
            &mut stdout,
            &mut stderr,
        ),
        0
    );
    let claude_json: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(home.join(".claude.json")).unwrap()).unwrap();
    assert_eq!(
        claude_json["mcpServers"]["pdd"]["command"],
        cargo_bin.to_string_lossy().as_ref()
    );
    assert_eq!(
        claude_json["mcpServers"]["pdd"]["args"],
        serde_json::json!(["mcp"])
    );
    let report = collect_doctor_report(&DoctorOptions {
        package_root: Some(&pkg_root),
        current_bin: Some(&cargo_bin),
        cwd: root,
        env: &env,
        home: Some(&home),
        json: true,
        check_login_shells: false,
        probe_timeout_ms: Some(1_000),
        node_version: Some("v22.16.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(None),
        spawn_override: None,
    });
    assert_eq!(report.checks.mcp.status, "ok", "{:?}", report.checks.mcp);
    assert!(
        report.findings.iter().all(|f| f.check != "mcp"),
        "{:?}",
        report.findings
    );
}
