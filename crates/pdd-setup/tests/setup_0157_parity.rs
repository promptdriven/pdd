//! Tests for 0.1.57 setup/doctor parity: PR #3745 (0-byte/BOM MCP JSON, unexposed uv/pipx
//! venvs, static dist-info METADATA version reads) and PR #3786 / #3734 (npm 12+ --allow-git=root).

use pdd_infra::subprocess::{run_direct_command, ExecResult};
use pdd_setup::doctor::{collect_doctor_report, DoctorOptions};
use pdd_setup::install::kind::{
    format_npm_install_command, is_git_install_spec, npm_command_for_install, InstallClassification,
};
use pdd_setup::install::path_diag::{diagnose_host_installs, DiagnoseHostOptions};
use pdd_setup::{run_setup, RunSetupOptions};
use std::collections::BTreeMap;
use std::fs;
use std::io::Cursor;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use tempfile::tempdir;

fn make_exec(path: &Path, body: &str) {
    if let Some(p) = path.parent() {
        fs::create_dir_all(p).unwrap();
    }
    fs::write(path, body).unwrap();
    let mut perms = fs::metadata(path).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(path, perms).unwrap();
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
    symlink(pkg_root.join("bin/pdd.mjs"), &current_bin).unwrap();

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
    symlink(pkg_root.join("bin/pdd.mjs"), &current_bin).unwrap();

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
    env.insert("PATH".to_string(), "/usr/bin:/bin".to_string());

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
    symlink(uv_bin.join("pdd"), local_bin.join("pdd")).unwrap();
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

    // 2. Exposed via '''exec' long-path trampoline script in ~/.local/bin/pdd
    fs::remove_file(local_bin.join("pdd")).unwrap();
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
fn pr_3786_git_install_spec_and_allow_git_root_for_npm_12() {
    // Positive Git specs
    for spec in [
        "github:promptdriven/pdd",
        "github:promptdriven/pdd#main",
        "gitlab:group/sub/repo",
        "bitbucket:team/repo",
        "gist:abcdef1234",
        "git+https://github.com/promptdriven/pdd.git#main",
        "git+ssh://git@github.com:promptdriven/pdd.git",
        "git+file:///tmp/my-repo",
        "https://github.com/promptdriven/pdd",
        "https://github.com/promptdriven/pdd.git",
        "https://example.com/custom/repo.git#v1",
        "git@github.com:promptdriven/pdd.git",
        "promptdriven/pdd",
        "promptdriven/pdd#main",
        "@promptdriven/pdd@github:promptdriven/pdd#main",
    ] {
        assert!(
            is_git_install_spec(spec),
            "expected Git spec to be detected: {spec}"
        );
    }

    // Negative (registry, archive, local path, unsafe) specs
    for spec in [
        "",
        "@promptdriven/pdd",
        "@promptdriven/pdd@latest",
        "@promptdriven/pdd@0.1.57",
        "pdd@1.0.0",
        "file:../local",
        "npm:other@1.0.0",
        "./local/pkg",
        "/abs/path",
        "https://registry.npmjs.org/@promptdriven/pdd/-/pdd-0.1.57.tgz",
        "https://github.com/promptdriven/pdd/archive/main.tar.gz",
        "github:promptdriven/pdd#",
        "github:promptdriven/pdd;rm -rf /",
        "https://999.0.0.1/org/repo.git",
    ] {
        assert!(
            !is_git_install_spec(spec),
            "expected non-Git spec to return false: {spec}"
        );
    }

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

    let git_cmd = npm_command_for_install(
        &npm_install,
        "install",
        "git+https://github.com/promptdriven/pdd.git#main",
        &env,
    );
    assert!(git_cmd.args.contains(&"--allow-git=root".to_string()));
    assert!(format_npm_install_command(
        &npm_install,
        "git+https://github.com/promptdriven/pdd.git#main"
    )
    .contains("--ignore-scripts --allow-git=root"));

    let reg_cmd =
        npm_command_for_install(&npm_install, "install", "@promptdriven/pdd@0.1.57", &env);
    assert!(!reg_cmd.args.contains(&"--allow-git=root".to_string()));
    assert!(
        !format_npm_install_command(&npm_install, "@promptdriven/pdd@0.1.57")
            .contains("--allow-git=root")
    );

    let uninstall_cmd = npm_command_for_install(
        &npm_install,
        "uninstall",
        "git+https://github.com/promptdriven/pdd.git#main",
        &env,
    );
    assert!(!uninstall_cmd.args.contains(&"--allow-git=root".to_string()));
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
        symlink(
            "../lib/node_modules/@promptdriven/pdd/bin/pdd.mjs",
            bin_dir.join("pdd"),
        )
        .unwrap();

        let mut env = BTreeMap::new();
        env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
        env.insert(
            "PATH".to_string(),
            format!("{}:/usr/bin:/bin", bin_dir.display()),
        );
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
    }
}
