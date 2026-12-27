//! Permanent regression tests for Fix Wave A (`pdd-setup`):
//! - [P0-02] Native Rust binary install detection (`"native-binary"`), safe `pdd update` &
//!   `check_cli_update` (never invokes `npm install -g` to overwrite native binary!)
//! - [P0-02] Preserves `npm-global`, `volta`, `pnpm`, `pypi`, `git-checkout` classification
//! - [P1-9 / P2-1] `pdd doctor` probes real `node --version` when on PATH, reports
//!   `node_version: null` (and `"native binary"`) when absent, and exits 0 with 0 issues

use pdd_infra::subprocess::run_direct_command;
use pdd_setup::doctor::{collect_doctor_report, format_doctor_report, DoctorOptions};
use pdd_setup::install::kind::{classify_install_kind, detect_native_pdd_binary, is_native_binary};
use pdd_setup::install::update::{
    check_cli_update, find_native_release_asset, run_cli_update, CliUpdateOptions,
};
use pdd_setup::skills::BUNDLED_VERSION;
use pdd_setup::{run_setup, RunSetupOptions};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::Cursor;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use tempfile::tempdir;

#[path = "../../test-support/executable.rs"]
mod test_executable;

fn write_fake_native_binary(path: &Path, magic: &[u8]) {
    let mut bytes = magic.to_vec();
    bytes.extend_from_slice(&[0u8; 64]);
    test_executable::write_executable(path, bytes, 0o755);
}

#[test]
fn p0_02_classify_native_binary_standalone_and_in_npm_prefix_while_preserving_node_installs() {
    let tmp = tempdir().unwrap();
    let env = BTreeMap::new();

    // 1. Standalone ELF binary in ~/.local/bin/pdd
    let local_bin = tmp.path().join("local/bin");
    write_fake_native_binary(&local_bin.join("pdd"), b"\x7fELF");
    assert!(is_native_binary(&local_bin.join("pdd")));
    assert_eq!(
        detect_native_pdd_binary(&local_bin),
        Some(fs::canonicalize(local_bin.join("pdd")).unwrap())
    );
    let c_elf = classify_install_kind(&local_bin, &env, None);
    assert_eq!(c_elf.kind, "native-binary");
    assert!(c_elf.hint.is_none());

    // 2. Standalone Mach-O 64-bit arm64 binary
    let mac_bin = tmp.path().join("mac/bin");
    write_fake_native_binary(&mac_bin.join("pdd"), &[0xcf, 0xfa, 0xed, 0xfe]);
    assert!(is_native_binary(&mac_bin.join("pdd")));
    assert_eq!(
        classify_install_kind(&mac_bin, &env, None).kind,
        "native-binary"
    );

    // 3. Native binary placed inside an npm-global prefix layout must NEVER classify as npm-global!
    let npm_native_pkg = tmp
        .path()
        .join("npm-native/lib/node_modules/@promptdriven/pdd");
    write_fake_native_binary(&npm_native_pkg.join("bin/pdd"), b"\x7fELF");
    fs::write(
        npm_native_pkg.join("package.json"),
        json!({ "name": "@promptdriven/pdd", "version": BUNDLED_VERSION, "bin": { "pdd": "bin/pdd" } })
            .to_string(),
    )
    .unwrap();
    assert_eq!(
        classify_install_kind(&npm_native_pkg, &env, None).kind,
        "native-binary"
    );

    // 4. Genuine Node.js npm-global install (bin/pdd.mjs script) stays "npm-global"
    let npm_node_pkg = tmp
        .path()
        .join("npm-node/lib/node_modules/@promptdriven/pdd");
    fs::create_dir_all(npm_node_pkg.join("bin")).unwrap();
    fs::write(npm_node_pkg.join("bin/pdd.mjs"), "#!/usr/bin/env node\n").unwrap();
    fs::write(
        npm_node_pkg.join("package.json"),
        json!({ "name": "@promptdriven/pdd", "version": "0.1.54", "bin": { "pdd": "bin/pdd.mjs" } })
            .to_string(),
    )
    .unwrap();
    assert_eq!(
        classify_install_kind(&npm_node_pkg, &env, None).kind,
        "npm-global"
    );

    // 5. Genuine Node.js Volta install stays "volta"
    let volta_home = tmp.path().join(".volta");
    let volta_pkg = volta_home
        .join("tools/image/packages/@promptdriven/pdd/lib/node_modules/@promptdriven/pdd");
    fs::create_dir_all(volta_home.join("bin")).unwrap();
    fs::create_dir_all(volta_pkg.join("bin")).unwrap();
    fs::write(volta_pkg.join("bin/pdd.mjs"), "#!/usr/bin/env node\n").unwrap();
    fs::write(
        volta_pkg.join("package.json"),
        json!({ "name": "@promptdriven/pdd", "version": "0.1.54", "bin": { "pdd": "bin/pdd.mjs" } })
            .to_string(),
    )
    .unwrap();
    assert_eq!(classify_install_kind(&volta_pkg, &env, None).kind, "volta");
}

#[test]
fn issue_3931_python_installs_name_the_tool_that_updates_them() {
    use pdd_setup::install::kind::python_update_command;
    use pdd_setup::release::{check_release_notice, ReleaseNoticeOptions};
    let tmp = tempdir().unwrap();
    let env = BTreeMap::new();
    let hint = |root: &Path| classify_install_kind(root, &env, None).hint.unwrap();

    let pip = tmp
        .path()
        .join("venv/lib/python3.12/site-packages/pdd_cli/_bundled");
    fs::create_dir_all(&pip).unwrap();
    assert_eq!(hint(&pip), "pip install -U pdd-cli");

    // A custom UV_TOOL_DIR: uv's receipt in the tool folder identifies the install.
    let uv_tool = tmp.path().join("my-uv-tools/pdd-cli");
    let uv = uv_tool.join("lib/python3.12/site-packages/pdd_cli/_bundled");
    fs::create_dir_all(&uv).unwrap();
    fs::write(uv_tool.join("uv-receipt.toml"), "[tool]\n").unwrap();
    assert_eq!(hint(&uv), "uv tool upgrade pdd-cli");

    let pipx = tmp
        .path()
        .join(".local/pipx/venvs/pdd-cli/lib/python3.12/site-packages/pdd_cli");
    fs::create_dir_all(&pipx).unwrap();
    assert_eq!(hint(&pipx), "pipx upgrade pdd-cli");

    let fetch = || Ok(json!([{ "tag_name": "v0.1.99", "draft": false }]));
    let notice = |package_root: Option<&Path>| {
        let update_command = python_update_command(package_root, &env);
        check_release_notice(&ReleaseNoticeOptions {
            current_version: "0.1.62",
            is_version_command: true,
            interactive: false,
            env: &env,
            state_home: Some(tmp.path()),
            now_ms: Some(1_700_000_000_000),
            fetch_override: Some(Some(&fetch)),
            update_command: update_command.as_deref(),
        })
        .unwrap()
    };
    assert!(notice(Some(&uv)).ends_with("To update, run: uv tool upgrade pdd-cli"));
    assert!(notice(None).ends_with("To update, run: pdd update"));
}

#[test]
fn p0_02_native_binary_update_and_check_never_run_npm_and_exit_0_when_current() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&home).unwrap();
    write_fake_native_binary(&bin_dir.join("pdd"), b"\x7fELF");

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PATH".to_string(),
        format!("{}:/usr/bin:/bin", bin_dir.display()),
    );
    env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());

    let spawn_count = AtomicUsize::new(0);
    let spy_spawn =
        |prog: &str, args: &[String], cwd: &Path, e: &BTreeMap<String, String>, t: u64| {
            spawn_count.fetch_add(1, Ordering::SeqCst);
            assert_ne!(
                prog, "npm",
                "pdd update on native binary MUST NEVER spawn npm!"
            );
            run_direct_command(prog, args, cwd, e, t)
        };

    // 1. Current == latest -> `run_cli_update` exits 0, "already up to date", 0 npm calls
    let same_tag = format!("v{BUNDLED_VERSION}");
    let fetch_same = |_: &str| -> Result<Value, String> {
        Ok(json!([{ "tag_name": same_tag, "draft": false, "prerelease": false }]))
    };
    let mut out = Vec::new();
    let mut err = Vec::new();
    let res = run_cli_update(
        &CliUpdateOptions {
            env: &env,
            package_root: &bin_dir,
            current_bin: None,
            home: Some(&home),
            cwd: tmp.path(),
            state_home: Some(&tmp.path().join("state")),
            uid_override: None,
            fetch_override: Some(&fetch_same),
            spawn_override: Some(&spy_spawn),
            skip_host_warnings: true,
            skip_delegated_setup: false,
        },
        &mut out,
        &mut err,
    );
    let stdout = String::from_utf8_lossy(&out);
    let stderr = String::from_utf8_lossy(&err);
    assert_eq!(res.exit_code, 0, "stderr={stderr}, stdout={stdout}");
    assert!(
        stdout.contains("is already up to date"),
        "expected up-to-date message, got: {stdout}"
    );
    assert!(!stderr.contains("npm install -g"));
    assert_eq!(spawn_count.load(Ordering::SeqCst), 0);

    // 2. `check_cli_update` (`--check`) when newer release exists -> exits 0, zero npm advice
    let fetch_newer = |_: &str| -> Result<Value, String> {
        Ok(json!([{
            "tag_name": "v9.9.9",
            "draft": false,
            "prerelease": false,
            "assets": [{
                "name": format!("pdd-{}-{}", std::env::consts::OS, std::env::consts::ARCH),
                "browser_download_url": format!("https://github.com/promptdriven/pdd/releases/download/v9.9.9/pdd-{}-{}", std::env::consts::OS, std::env::consts::ARCH),
                "digest": "sha256:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
            }]
        }]))
    };
    let mut chk_out = Vec::new();
    let mut chk_err = Vec::new();
    let chk = check_cli_update(
        &CliUpdateOptions {
            env: &env,
            package_root: &bin_dir,
            current_bin: None,
            home: Some(&home),
            cwd: tmp.path(),
            state_home: Some(&tmp.path().join("state")),
            uid_override: None,
            fetch_override: Some(&fetch_newer),
            spawn_override: Some(&spy_spawn),
            skip_host_warnings: true,
            skip_delegated_setup: false,
        },
        &mut chk_out,
        &mut chk_err,
    );
    let chk_stdout = String::from_utf8_lossy(&chk_out);
    assert_eq!(
        chk.exit_code,
        0,
        "stderr={}",
        String::from_utf8_lossy(&chk_err)
    );
    assert!(chk_stdout.contains("9.9.9"), "stdout={chk_stdout}");
    assert!(!chk_stdout.contains("npm install -g"));

    // 3. `run_cli_update` on native binary placed inside npm prefix when newer version exists:
    //    NEVER runs `npm`, NEVER suggests `npm install -g`!
    let npm_native_pkg = tmp.path().join("prefix/lib/node_modules/@promptdriven/pdd");
    write_fake_native_binary(&npm_native_pkg.join("bin/pdd"), b"\x7fELF");
    fs::write(
        npm_native_pkg.join("package.json"),
        json!({ "name": "@promptdriven/pdd", "version": BUNDLED_VERSION, "bin": { "pdd": "bin/pdd" } })
            .to_string(),
    )
    .unwrap();
    let mut up_out = Vec::new();
    let mut up_err = Vec::new();
    let up_res = run_cli_update(
        &CliUpdateOptions {
            env: &env,
            package_root: &npm_native_pkg,
            current_bin: None,
            home: Some(&home),
            cwd: tmp.path(),
            state_home: Some(&tmp.path().join("state")),
            uid_override: None,
            fetch_override: Some(&fetch_newer),
            spawn_override: Some(&spy_spawn),
            skip_host_warnings: true,
            skip_delegated_setup: false,
        },
        &mut up_out,
        &mut up_err,
    );
    let up_stderr = String::from_utf8_lossy(&up_err);
    assert_eq!(up_res.exit_code, 1);
    assert!(
        up_stderr.contains("https://github.com/promptdriven/pdd/releases/tag/v9.9.9"),
        "expected GitHub release URL, got: {up_stderr}"
    );
    assert!(
        !up_stderr.contains("npm install -g"),
        "native update must NEVER suggest npm install -g: {up_stderr}"
    );
    assert_eq!(spawn_count.load(Ordering::SeqCst), 0);

    // 4. Asset matching accepts trusted GitHub URL + sha256 and rejects untrusted URLs.
    let trusted = json!({
        "assets": [
            {
                "name": "pdd-darwin-arm64",
                "browser_download_url": "https://evil.example.com/pdd-darwin-arm64",
                "digest": "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
            },
            {
                "name": "pdd-macos-aarch64",
                "browser_download_url": "https://github.com/promptdriven/pdd/releases/download/v0.2.0/pdd-macos-aarch64",
                "digest": "sha256:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
            }
        ]
    });
    let matched = find_native_release_asset(&trusted, "macos", "aarch64").unwrap();
    assert_eq!(matched.name, "pdd-macos-aarch64");
    assert!(matched.is_direct_binary);
    assert_eq!(
        matched.sha256.as_deref(),
        Some("bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb")
    );
}

#[test]
fn p1_9_doctor_probes_real_node_and_reports_null_without_fabricating_22_16_0() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let bin_dir = tmp.path().join("bin");
    let cwd = tmp.path().join("work");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();
    let pdd_bin = bin_dir.join("pdd");
    write_fake_native_binary(&pdd_bin, b"\x7fELF");

    // Clean PATH containing ONLY our temp bin dir (NO `node` binary anywhere on PATH!).
    let mut env_no_node = BTreeMap::new();
    env_no_node.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env_no_node.insert("PATH".to_string(), bin_dir.to_string_lossy().into_owned());
    env_no_node.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());

    // Install skills so doctor sees a clean healthy native setup.
    let mut setup_out = Vec::new();
    let mut setup_err = Vec::new();
    let setup_rc = run_setup(
        &RunSetupOptions {
            package_root: None,
            current_bin: Some(&pdd_bin),
            cwd: &cwd,
            env: &env_no_node,
            yes: true,
            update: false,
            interactive: false,
            skills_dir: None,
            skip_host_warnings: true,
            agents: &[],
            prompt_space: false,
        },
        Cursor::new(Vec::<u8>::new()),
        &mut setup_out,
        &mut setup_err,
    );
    // Without git/Node on PATH, setup still installs skills cleanly (exit 0) and prints Needs action (never Ready!).
    assert_eq!(
        setup_rc,
        0,
        "setup stdout={} stderr={}",
        String::from_utf8_lossy(&setup_out),
        String::from_utf8_lossy(&setup_err)
    );
    let setup_stdout = String::from_utf8_lossy(&setup_out);
    assert!(
        !setup_stdout.contains("Step 6/6 — Ready!"),
        "{setup_stdout}"
    );
    assert!(
        setup_stdout.contains("Step 6/6 — Next") && setup_stdout.contains("Setup incomplete: "),
        "{setup_stdout}"
    );
    assert!(home.join(".agents/skills/pdd/SKILL.md").is_file());
    assert!(!home.join(".claude/skills").exists());
    assert!(!home.join(".claude.json").exists());

    // 1. No `node` on PATH: node_version MUST be None (JSON null), never fabricated "22.16.0",
    //    and doctor reports a clear node-missing warning (exit 1, not silent pass).
    let report_no_node = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: Some(&pdd_bin),
        cwd: &cwd,
        env: &env_no_node,
        home: Some(&home),
        json: true,
        check_login_shells: false,
        probe_timeout_ms: Some(1000),
        node_version: None,
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: None,
        spawn_override: None,
        hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
        cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
    });
    assert_eq!(report_no_node.exit_code, 1, "{report_no_node:?}");
    assert!(!report_no_node.ok);
    assert_eq!(report_no_node.summary.issues, 1);
    assert_eq!(report_no_node.checks.runtime.install_kind, "native-binary");
    assert_eq!(report_no_node.checks.runtime.status, "warn");
    assert_eq!(report_no_node.checks.runtime.node_version, None);
    assert!(report_no_node
        .findings
        .iter()
        .any(|f| f.code == "node-missing"));
    let json_val = serde_json::to_value(&report_no_node).unwrap();
    assert!(json_val["checks"]["runtime"]["node_version"].is_null());
    let text_no_node = format_doctor_report(&report_no_node, Some(&home.to_string_lossy()));
    assert!(
        text_no_node.contains("native binary") && text_no_node.contains("22.16.0"),
        "expected 'native binary' and 22.16.0 guidance in output: {text_no_node}"
    );
    assert!(
        !text_no_node.contains("Node v22.16.0"),
        "must not fabricate Node v22.16.0: {text_no_node}"
    );

    // 2. Real `node` on PATH (mock script printing v23.4.5): probes actual version and passes!
    //    Keep PATH isolated to `bin_dir` so a global `/usr/bin/pdd` on the host does not leak in.
    let fake_node = bin_dir.join("node");
    test_executable::write_executable(&fake_node, "#!/bin/sh\necho v23.4.5\n", 0o755);
    let env_with_node = env_no_node.clone();
    let report_with_node = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: Some(&pdd_bin),
        cwd: &cwd,
        env: &env_with_node,
        home: Some(&home),
        json: true,
        check_login_shells: false,
        probe_timeout_ms: Some(1000),
        node_version: None,
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: None,
        spawn_override: None,
        hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
        cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
    });
    assert_eq!(report_with_node.exit_code, 0);
    assert_eq!(report_with_node.summary.issues, 0);
    assert_eq!(
        report_with_node.checks.runtime.node_version.as_deref(),
        Some("23.4.5")
    );
    let text_with_node = format_doctor_report(&report_with_node, Some(&home.to_string_lossy()));
    assert!(text_with_node.contains("Node v23.4.5"));

    // 3. Old `node` v18.19.0 on PATH reports clearly as node-too-old (not silent pass).
    test_executable::write_executable(&fake_node, "#!/bin/sh\necho v18.19.0\n", 0o755);
    let report_old_node = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: Some(&pdd_bin),
        cwd: &cwd,
        env: &env_with_node,
        home: Some(&home),
        json: true,
        check_login_shells: false,
        probe_timeout_ms: Some(1000),
        node_version: None,
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: None,
        spawn_override: None,
        hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
        cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
    });
    assert_eq!(report_old_node.exit_code, 1);
    assert_eq!(report_old_node.summary.issues, 1);
    assert_eq!(
        report_old_node.checks.runtime.node_version.as_deref(),
        Some("18.19.0")
    );
    assert_eq!(report_old_node.checks.runtime.status, "warn");
    assert!(report_old_node
        .findings
        .iter()
        .any(|f| f.code == "node-too-old"));

    // 4. An explicit old node_version is reported clearly as node-too-old.
    let report_explicit_old = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: Some(&pdd_bin),
        cwd: &cwd,
        env: &env_no_node,
        home: Some(&home),
        json: true,
        check_login_shells: false,
        probe_timeout_ms: Some(1000),
        node_version: Some("20.18.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: None,
        spawn_override: None,
        hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
        cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
    });
    assert_eq!(report_explicit_old.exit_code, 1);
    assert_eq!(report_explicit_old.checks.runtime.status, "warn");
    assert!(report_explicit_old
        .findings
        .iter()
        .any(|f| f.check == "runtime" && f.code == "node-too-old"));
}

// Hosted pdd commands delegate through @promptdriven/runtime-client, requiring Node >= 22.16.0.
#[test]
fn doctor_on_npm_install_enforces_node_22_16_floor() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let cwd = tmp.path().join("work");
    let bin_dir = tmp.path().join("npm-global/bin");
    let pkg_root = tmp
        .path()
        .join("npm-global/lib/node_modules/@promptdriven/pdd");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();
    fs::create_dir_all(pkg_root.join("bin")).unwrap();
    fs::create_dir_all(&bin_dir).unwrap();
    fs::write(
        pkg_root.join("package.json"),
        r#"{"name":"@promptdriven/pdd","version":"0.1.68","bin":{"pdd":"bin/pdd.mjs"}}"#,
    )
    .unwrap();
    test_executable::write_executable(
        &pkg_root.join("bin/pdd.mjs"),
        "#!/usr/bin/env node\n",
        0o755,
    );
    let current_bin = bin_dir.join("pdd");
    std::os::unix::fs::symlink(pkg_root.join("bin/pdd.mjs"), &current_bin).unwrap();
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert("PATH".to_string(), bin_dir.to_string_lossy().into_owned());
    env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());

    for (node, want_status) in [
        (Some("v18.19.0"), "warn"),
        (Some("20.11.1"), "warn"),
        (Some("v22.15.9"), "warn"),
        (Some("v22.16.0"), "ok"),
        (Some("v24.1.0"), "ok"),
        (None, "warn"),
    ] {
        let report = collect_doctor_report(&DoctorOptions {
            package_root: Some(&pkg_root),
            current_bin: Some(&current_bin),
            cwd: &cwd,
            env: &env,
            home: Some(&home),
            json: true,
            check_login_shells: false,
            probe_timeout_ms: Some(1000),
            node_version: node,
            system_roots: Some(&[]),
            login_shells: Some(&[]),
            uid_override: None,
            spawn_override: None,
            hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
            cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
        });
        let runtime = &report.checks.runtime;
        assert_ne!(runtime.install_kind, "native-binary", "{node:?}");
        assert_eq!(
            runtime.status, want_status,
            "{node:?}: {:?}",
            report.findings
        );
    }
}

#[test]
fn wave_c_item3_native_binary_never_classifies_as_npm_global_when_pdd_package_root_points_to_npm_prefix(
) {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let native_dir = tmp.path().join("native-bin");
    let fake_npm_pkg = tmp
        .path()
        .join("npm-prefix/lib/node_modules/@promptdriven/pdd");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(fake_npm_pkg.join("bin")).unwrap();

    let native_bin = native_dir.join("pdd");
    write_fake_native_binary(&native_bin, b"\x7fELF");
    // Fake npm-global JS package with `bin/pdd.mjs` + `package.json`
    fs::write(
        fake_npm_pkg.join("bin/pdd.mjs"),
        "#!/usr/bin/env node\nconsole.log('legacy');\n",
    )
    .unwrap();
    fs::write(
        fake_npm_pkg.join("package.json"),
        json!({
            "name": "@promptdriven/pdd",
            "version": BUNDLED_VERSION,
            "bin": { "pdd": "bin/pdd.mjs" }
        })
        .to_string(),
    )
    .unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_PACKAGE_ROOT".to_string(),
        fake_npm_pkg.to_string_lossy().into_owned(),
    );
    env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());

    let spawn_count = AtomicUsize::new(0);
    let spy_spawn =
        |prog: &str, args: &[String], cwd: &Path, e: &BTreeMap<String, String>, t: u64| {
            spawn_count.fetch_add(1, Ordering::SeqCst);
            assert_ne!(prog, "npm", "native binary must never invoke npm");
            run_direct_command(prog, args, cwd, e, t)
        };
    let fetch_newer = |_: &str| -> Result<Value, String> {
        Ok(json!([{ "tag_name": "v9.9.9", "draft": false, "prerelease": false }]))
    };

    // 1. `run_cli_update` with `current_bin: Some(&native_bin)` and `package_root: &fake_npm_pkg`
    let mut up_out = Vec::new();
    let mut up_err = Vec::new();
    let up_res = run_cli_update(
        &CliUpdateOptions {
            env: &env,
            package_root: &fake_npm_pkg,
            current_bin: Some(&native_bin),
            home: Some(&home),
            cwd: tmp.path(),
            state_home: Some(&tmp.path().join("state")),
            uid_override: None,
            fetch_override: Some(&fetch_newer),
            spawn_override: Some(&spy_spawn),
            skip_host_warnings: true,
            skip_delegated_setup: true,
        },
        &mut up_out,
        &mut up_err,
    );
    let up_stderr = String::from_utf8_lossy(&up_err);
    assert_eq!(up_res.exit_code, 1);
    assert!(
        !up_stderr.contains("npm install -g"),
        "must not recommend npm install -g for native binary: {up_stderr}"
    );
    assert_eq!(spawn_count.load(Ordering::SeqCst), 0);

    // 2. `check_cli_update` (`--check`) with `current_bin: Some(&native_bin)` and `package_root: &fake_npm_pkg`
    let mut chk_out = Vec::new();
    let mut chk_err = Vec::new();
    let chk_res = check_cli_update(
        &CliUpdateOptions {
            env: &env,
            package_root: &fake_npm_pkg,
            current_bin: Some(&native_bin),
            home: Some(&home),
            cwd: tmp.path(),
            state_home: Some(&tmp.path().join("state")),
            uid_override: None,
            fetch_override: Some(&fetch_newer),
            spawn_override: Some(&spy_spawn),
            skip_host_warnings: true,
            skip_delegated_setup: true,
        },
        &mut chk_out,
        &mut chk_err,
    );
    let chk_stdout = String::from_utf8_lossy(&chk_out);
    assert_eq!(chk_res.exit_code, 0);
    assert!(chk_stdout.contains("9.9.9"), "stdout={chk_stdout}");
    assert!(
        chk_stdout.contains("https://github.com/promptdriven/pdd/releases/tag/v9.9.9"),
        "expected native release URL in --check output, got: {chk_stdout}"
    );
    assert_eq!(spawn_count.load(Ordering::SeqCst), 0);
}

#[test]
fn wave_c_item4_version_metadata_enforces_single_total_deadline_across_headers_and_body() {
    use pdd_setup::release::get_version_metadata_with_deadline;
    use std::io::{ErrorKind, Read, Write};
    use std::net::{TcpListener, TcpStream};
    use std::sync::atomic::AtomicBool;
    use std::sync::{Arc, Condvar, Mutex};
    use std::time::{Duration, Instant};

    fn wait_or_stop(stop_signal: &(Mutex<bool>, Condvar), dur: Duration) -> bool {
        let (lock, cvar) = stop_signal;
        let mut stopped = lock.lock().unwrap();
        let until = Instant::now() + dur;
        while !*stopped {
            let remaining = until.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                return false;
            }
            let (guard, _) = cvar.wait_timeout(stopped, remaining).unwrap();
            stopped = guard;
        }
        true
    }

    fn read_request_or_stop(stream: &mut TcpStream, stop_signal: &(Mutex<bool>, Condvar)) -> bool {
        let _ = stream.set_read_timeout(Some(Duration::from_millis(50)));
        let mut req = Vec::new();
        let mut buf = [0u8; 1024];
        loop {
            if *stop_signal.0.lock().unwrap() {
                return false;
            }
            match stream.read(&mut buf) {
                Ok(0) => return false,
                Ok(n) => {
                    req.extend_from_slice(&buf[..n]);
                    if req.windows(4).any(|w| w == b"\r\n\r\n") || req.len() >= 4096 {
                        return true;
                    }
                }
                Err(e)
                    if matches!(
                        e.kind(),
                        ErrorKind::WouldBlock | ErrorKind::TimedOut | ErrorKind::Interrupted
                    ) =>
                {
                    continue;
                }
                Err(_) => return false,
            }
        }
    }

    // 1. Slow-trickle body (immediate headers + 50 * 200ms = 10s trickle against 500ms deadline):
    //    - Proves the client actually connected and received headers + partial body (`headers_sent`),
    //      rejecting non-connecting sleep stubs.
    //    - Each chunk gap (200ms) is well below the 500ms deadline, so a broken per-read/per-chunk
    //      timeout reset keeps reading to completion at ~10s and fails.
    //    - Generous 5s wall-clock ceiling (10x headroom) prevents CI scheduling jitter flakes while
    //      `!completed_before_abort` proves abort happened before the 10s body finished.
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let stop_signal = Arc::new((Mutex::new(false), Condvar::new()));
        let accepted = Arc::new(AtomicBool::new(false));
        let headers_sent = Arc::new(AtomicBool::new(false));
        let body_completed = Arc::new(AtomicBool::new(false));

        let srv_stop = Arc::clone(&stop_signal);
        let srv_accepted = Arc::clone(&accepted);
        let srv_headers = Arc::clone(&headers_sent);
        let srv_completed = Arc::clone(&body_completed);
        let srv_thread = std::thread::spawn(move || {
            if let Ok((mut stream, _)) = listener.accept() {
                srv_accepted.store(true, Ordering::SeqCst);
                if !read_request_or_stop(&mut stream, &srv_stop) {
                    return;
                }
                if stream
                    .write_all(
                        b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nTransfer-Encoding: chunked\r\n\r\n10\r\n{\"engine_sha\":\"a\r\n",
                    )
                    .is_err()
                    || stream.flush().is_err()
                {
                    return;
                }
                srv_headers.store(true, Ordering::SeqCst);
                for _ in 0..50 {
                    if wait_or_stop(&srv_stop, Duration::from_millis(200)) {
                        return;
                    }
                    if stream.write_all(b"1\r\na\r\n").is_err() || stream.flush().is_err() {
                        return;
                    }
                }
                if stream.write_all(b"2\r\n\"}\r\n0\r\n\r\n").is_ok() && stream.flush().is_ok() {
                    srv_completed.store(true, Ordering::SeqCst);
                }
            }
        });

        let origin = format!("http://127.0.0.1:{}", addr.port());
        let start = Instant::now();
        let res = get_version_metadata_with_deadline(&origin, "tok", Duration::from_millis(500));
        let elapsed = start.elapsed();

        let headers_sent_before_abort = headers_sent.load(Ordering::SeqCst);
        let completed_before_abort = body_completed.load(Ordering::SeqCst);
        {
            let (lock, cvar) = &*stop_signal;
            *lock.lock().unwrap() = true;
            cvar.notify_all();
        }
        if !accepted.load(Ordering::SeqCst) {
            let _ = TcpStream::connect(addr);
        }
        srv_thread.join().expect("trickle server thread panicked");

        assert!(
            res.is_none(),
            "slow trickled body must abort at total deadline"
        );
        assert!(
            headers_sent_before_abort,
            "client must actually connect and receive headers before deadline abort"
        );
        assert!(
            !completed_before_abort,
            "server must not finish streaming the 10s body before client aborts"
        );
        assert!(
            elapsed >= Duration::from_millis(450) && elapsed < Duration::from_secs(5),
            "expected abort near 500ms total deadline (well below 10s server trickle), got {elapsed:?}"
        );
    }

    // 2. Split-phase headers + body (350ms pre-header + 450ms body = 800ms against 600ms deadline):
    //    - Each individual phase fits under 600ms, so a broken implementation that resets a fresh
    //      600ms deadline after headers (or ignores the deadline with a hardcoded 1s-4s timeout)
    //      receives `Some(...)` and fails `res.is_none()` without needing a tight wall-clock cap.
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let stop_signal = Arc::new((Mutex::new(false), Condvar::new()));
        let accepted = Arc::new(AtomicBool::new(false));

        let srv_stop = Arc::clone(&stop_signal);
        let srv_accepted = Arc::clone(&accepted);
        let srv_thread = std::thread::spawn(move || {
            if let Ok((mut stream, _)) = listener.accept() {
                srv_accepted.store(true, Ordering::SeqCst);
                if !read_request_or_stop(&mut stream, &srv_stop) {
                    return;
                }
                if wait_or_stop(&srv_stop, Duration::from_millis(350)) {
                    return;
                }
                if stream
                    .write_all(
                        b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nTransfer-Encoding: chunked\r\n\r\n10\r\n{\"engine_sha\":\"a\r\n",
                    )
                    .is_err()
                    || stream.flush().is_err()
                {
                    return;
                }
                if wait_or_stop(&srv_stop, Duration::from_millis(450)) {
                    return;
                }
                let _ = stream.write_all(b"2\r\n\"}\r\n0\r\n\r\n");
                let _ = stream.flush();
            }
        });

        let origin = format!("http://127.0.0.1:{}", addr.port());
        let start = Instant::now();
        let res = get_version_metadata_with_deadline(&origin, "tok", Duration::from_millis(600));
        let elapsed = start.elapsed();

        {
            let (lock, cvar) = &*stop_signal;
            *lock.lock().unwrap() = true;
            cvar.notify_all();
        }
        if !accepted.load(Ordering::SeqCst) {
            let _ = TcpStream::connect(addr);
        }
        srv_thread
            .join()
            .expect("split-phase server thread panicked");

        assert!(
            res.is_none(),
            "split headers (350ms) + body (450ms) must abort under single 600ms total deadline"
        );
        assert!(
            elapsed >= Duration::from_millis(550) && elapsed < Duration::from_secs(5),
            "expected abort near 600ms total deadline, got {elapsed:?}"
        );
    }
}

#[test]
fn npm_native_launcher_skips_git_checkout_update_while_standalone_stays_native_binary() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("pdd-git-checkout");
    fs::create_dir_all(repo.join(".git")).unwrap();
    fs::write(
        repo.join("package.json"),
        format!(r#"{{"name":"@promptdriven/pdd","version":"{BUNDLED_VERSION}"}}"#),
    )
    .unwrap();
    let native_bin = tmp.path().join("pdd");
    test_executable::write_executable(&native_bin, b"\x7fELFmocknative", 0o755);
    let home = tmp.path().join("home");
    fs::create_dir_all(&home).unwrap();
    let fetch_same = |_url: &str| {
        Ok(json!({
            "tag_name": format!("v{BUNDLED_VERSION}"),
            "assets": []
        }))
    };

    // 1. Standalone native binary (no PDD_LAUNCHER=npm-native) classifies as native-binary
    // and never skips as a git checkout.
    let mut standalone_env = BTreeMap::new();
    standalone_env.insert(
        "PDD_PACKAGE_ROOT".to_string(),
        repo.to_string_lossy().into_owned(),
    );
    let mut out1 = Vec::new();
    let mut err1 = Vec::new();
    let standalone_res = run_cli_update(
        &CliUpdateOptions {
            env: &standalone_env,
            package_root: &repo,
            current_bin: Some(&native_bin),
            home: Some(&home),
            cwd: tmp.path(),
            state_home: Some(&tmp.path().join("state1")),
            uid_override: None,
            fetch_override: Some(&fetch_same),
            spawn_override: None,
            skip_host_warnings: true,
            skip_delegated_setup: true,
        },
        &mut out1,
        &mut err1,
    );
    let err1_str = String::from_utf8_lossy(&err1);
    assert_eq!(standalone_res.exit_code, 0, "stderr={err1_str}");
    assert!(
        !err1_str.contains("skips a Git checkout"),
        "standalone native binary must not classify as git-checkout: {err1_str}"
    );

    // 2. When launched via bin/pdd.mjs (PDD_LAUNCHER=npm-native) inside a Git checkout,
    // update skips the Git checkout with exit 1 matching JS `pdd update`.
    let mut launcher_env = standalone_env.clone();
    launcher_env.insert("PDD_LAUNCHER".to_string(), "npm-native".to_string());
    let mut out2 = Vec::new();
    let mut err2 = Vec::new();
    let launcher_res = run_cli_update(
        &CliUpdateOptions {
            env: &launcher_env,
            package_root: &repo,
            current_bin: Some(&native_bin),
            home: Some(&home),
            cwd: tmp.path(),
            state_home: Some(&tmp.path().join("state2")),
            uid_override: None,
            fetch_override: Some(&fetch_same),
            spawn_override: None,
            skip_host_warnings: true,
            skip_delegated_setup: true,
        },
        &mut out2,
        &mut err2,
    );
    let err2_str = String::from_utf8_lossy(&err2);
    assert_eq!(launcher_res.exit_code, 1);
    assert!(
        err2_str.contains("skips a Git checkout"),
        "expected git-checkout skip message, got: {err2_str}"
    );
}

#[test]
fn plain_pip_update_refuses_and_never_self_replaces() {
    let tmp = tempdir().unwrap();
    let venv = tmp.path().join("venv");
    let pkg = venv.join("lib/python3.12/site-packages/pdd_cli");
    let native_bin = pkg.join("_bin/pdd");
    write_fake_native_binary(&native_bin, b"\x7fELF");
    let bytes = fs::read(&native_bin).unwrap();
    let link = venv.join("bin/pdd");
    fs::create_dir_all(link.parent().unwrap()).unwrap();
    std::os::unix::fs::symlink(&native_bin, &link).unwrap();

    for (launcher, root, bin) in [
        (Some("pypi-native"), pkg.as_path(), native_bin.as_path()),
        (None, pkg.as_path(), native_bin.as_path()),
        (None, tmp.path(), link.as_path()),
    ] {
        let mut env = BTreeMap::new();
        if let Some(value) = launcher {
            env.insert("PDD_LAUNCHER".to_string(), value.to_string());
        }
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let result = run_cli_update(
            &CliUpdateOptions {
                env: &env,
                package_root: root,
                current_bin: Some(bin),
                home: Some(tmp.path()),
                cwd: tmp.path(),
                state_home: None,
                uid_override: None,
                fetch_override: Some(&|_| panic!("unexpected GitHub lookup")),
                spawn_override: Some(&|_, _, _, _, _| panic!("unexpected child process")),
                skip_host_warnings: true,
                skip_delegated_setup: false,
            },
            &mut out,
            &mut err,
        );
        let err = String::from_utf8(err).unwrap();
        assert_eq!(result.exit_code, 1, "{err}");
        assert!(err.contains("a Python (PyPI) installation"), "{err}");
        assert!(err.contains("Run `pip install -U pdd-cli`"), "{err}");
        assert_eq!(fs::read(&native_bin).unwrap(), bytes);
    }
}

#[test]
fn npm_release_update_waits_for_publication_without_installing_source() {
    use std::cell::RefCell;

    let (platform, binary) = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("linux", "x86_64") => ("linux-x64", "pdd"),
        ("linux", "aarch64") => ("linux-arm64", "pdd"),
        ("macos", "x86_64") => ("darwin-x64", "pdd"),
        ("macos", "aarch64") => ("darwin-arm64", "pdd"),
        _ => return,
    };
    for (current, registry, expected_spec, repair) in [
        ("0.1.61", Some("0.1.61"), None, false),
        (
            "0.1.60",
            Some("0.1.61"),
            Some("@promptdriven/pdd@0.1.61"),
            false,
        ),
        ("0.1.61", None, None, false),
        ("0.1.62", Some("0.1.61"), None, false),
        (
            "0.1.63",
            Some("0.1.63"),
            Some("@promptdriven/pdd@0.1.63"),
            true,
        ),
    ] {
        let tmp = tempdir().unwrap();
        let package = tmp.path().join("lib/node_modules/@promptdriven/pdd");
        fs::create_dir_all(&package).unwrap();
        let metadata = package.join("package.json");
        let write_version = |version: &str| {
            fs::write(
                &metadata,
                json!({"name": "@promptdriven/pdd", "version": version}).to_string(),
            )
            .unwrap();
        };
        write_version(current);
        let native_bin = package
            .join("node_modules/@promptdriven")
            .join(format!("pdd-{platform}"))
            .join("bin")
            .join(binary);
        let native_manifest = native_bin
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .join("package.json");
        fs::create_dir_all(native_bin.parent().unwrap()).unwrap();
        let write_native_version = |version: &str| {
            fs::write(&native_manifest, json!({"version": version}).to_string()).unwrap();
        };
        write_native_version(current);
        let write_bin = |file: &[u8]| {
            test_executable::write_executable(&native_bin, file, 0o755);
        };
        if repair {
            write_bin(b"\x7fELF");
        } else {
            write_bin(b"#!/bin/sh\nexit 0\n");
        }

        let calls = RefCell::new(Vec::new());
        let fetch = |_: &str| Ok(json!([{"tag_name": "v0.1.63"}]));
        let spawn = |command: &str,
                     args: &[String],
                     cwd: &Path,
                     env: &BTreeMap<String, String>,
                     timeout| {
            assert_eq!(command, "npm");
            calls.borrow_mut().push(args.to_vec());
            let script = match args[0].as_str() {
                "view" => {
                    assert!(args.iter().any(|arg| arg == "@promptdriven/pdd@latest"));
                    match registry {
                        Some(version) => format!("printf '%s\\n' '\"{version}\"'"),
                        None => "echo 'npm error code ETARGET' >&2; exit 1".into(),
                    }
                }
                "install" => {
                    assert_eq!(args.last().map(String::as_str), expected_spec);
                    assert!(!args
                        .iter()
                        .any(|arg| arg.starts_with("--allow-git") || arg == "--force"));
                    assert!(
                        args.iter().any(|arg| arg == "--include=optional"),
                        "{args:?}"
                    );
                    if repair {
                        write_bin(b"#!/bin/sh\nexit 0\n");
                    }
                    write_version(registry.unwrap());
                    write_native_version(registry.unwrap());
                    "exit 0".into()
                }
                other => panic!("unexpected npm action {other}"),
            };
            run_direct_command("/bin/sh", &["-c".into(), script], cwd, env, timeout)
        };
        let state = tmp.path().join("state");
        let env = BTreeMap::from([
            ("HOME".into(), tmp.path().to_string_lossy().into_owned()),
            ("PDD_STATE_DIR".into(), state.to_string_lossy().into_owned()),
        ]);
        let mut out = Vec::new();
        let mut err = Vec::new();
        let result = run_cli_update(
            &CliUpdateOptions {
                env: &env,
                package_root: &package,
                current_bin: None,
                home: Some(tmp.path()),
                cwd: tmp.path(),
                state_home: Some(&state),
                uid_override: None,
                fetch_override: Some(&fetch),
                spawn_override: Some(&spawn),
                skip_host_warnings: true,
                skip_delegated_setup: true,
            },
            &mut out,
            &mut err,
        );
        let warning = String::from_utf8(err).unwrap().to_ascii_lowercase();
        assert_eq!(result.exit_code, 0, "{warning}");
        if repair {
            assert!(warning.is_empty(), "{warning}");
            assert!(native_bin.is_file());
            assert!(String::from_utf8(out).unwrap().contains("native engine"));
        } else {
            assert!(warning.contains("0.1.63") && warning.contains("publishing"));
            assert!(warning.contains("try again") && warning.contains("few minutes"));
        }
        assert_eq!(result.cli_updated, expected_spec.is_some());
        assert_eq!(
            result.to_version.as_deref(),
            if expected_spec.is_some() {
                registry
            } else {
                Some(current)
            }
        );
        assert_eq!(
            calls.borrow().len(),
            if expected_spec.is_some() { 2 } else { 1 }
        );
    }
}

#[test]
fn npm_release_update_reads_real_npm_view_replies_and_continues_past_unreadable_ones() {
    // Saved stdout of `npm view -g --prefix P @promptdriven/pdd@latest version --json --prefer-online`
    // from npm 10.9, 11.21 and 12.2.
    let fixtures =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../test/fixtures/npm-view-version");
    let mut cases: Vec<(String, &str, &str)> = ["npm-10.json", "npm-11.json", "npm-12.json"]
        .iter()
        .map(|name| {
            (
                format!("cat '{}'", fixtures.join(name).display()),
                "0.1.64",
                "0.1.63",
            )
        })
        .collect();
    // Unreadable replies install the GitHub release and let npm report a real error.
    for reply in [
        "[]",
        r#"["0.1.64","0.1.63"]"#,
        "[64]",
        r#"{"version":"0.1.64"}"#,
    ] {
        cases.push((format!("printf '%s\\n' '{reply}'"), "0.1.65", "0.1.63"));
    }
    cases.push((
        "echo 'npm error code ECONNRESET' >&2; exit 1".into(),
        "0.1.65",
        "0.1.63",
    ));
    // Without a native engine, an unreadable reply repairs the installed version when it is current or newer.
    let platform = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("linux", "x86_64") => Some("linux-x64"),
        ("linux", "aarch64") => Some("linux-arm64"),
        ("macos", "x86_64") => Some("darwin-x64"),
        ("macos", "aarch64") => Some("darwin-arm64"),
        _ => None,
    };
    if platform.is_some() {
        cases.push(("printf '[]\\n'".into(), "0.1.65", "0.1.65"));
        cases.push(("printf '[]\\n'".into(), "0.1.66", "0.1.66"));
    }

    for (view_script, installed, current) in cases {
        let tmp = tempdir().unwrap();
        let package = tmp.path().join("lib/node_modules/@promptdriven/pdd");
        fs::create_dir_all(&package).unwrap();
        let metadata = package.join("package.json");
        let write_version = |version: &str| {
            fs::write(
                &metadata,
                json!({"name": "@promptdriven/pdd", "version": version}).to_string(),
            )
            .unwrap();
        };
        write_version(current);
        let calls = std::cell::RefCell::new(Vec::new());
        let fetch = |_: &str| Ok(json!([{"tag_name": "v0.1.65"}]));
        let spawn = |command: &str,
                     args: &[String],
                     cwd: &Path,
                     env: &BTreeMap<String, String>,
                     timeout| {
            assert_eq!(command, "npm");
            calls.borrow_mut().push(args.to_vec());
            let script = if args[0] == "view" {
                view_script.clone()
            } else {
                if let Some(platform) =
                    platform.filter(|_| args.iter().any(|a| a == "--include=optional"))
                {
                    let native = package.parent().unwrap().join(format!("pdd-{platform}"));
                    write_fake_native_binary(&native.join("bin/pdd"), b"#!/bin/sh\n");
                    fs::write(
                        native.join("package.json"),
                        json!({"version": installed}).to_string(),
                    )
                    .unwrap();
                }
                write_version(installed);
                "exit 0".to_string()
            };
            run_direct_command("/bin/sh", &["-c".into(), script], cwd, env, timeout)
        };
        let state = tmp.path().join("state");
        let env = BTreeMap::from([
            ("HOME".into(), tmp.path().to_string_lossy().into_owned()),
            ("PDD_STATE_DIR".into(), state.to_string_lossy().into_owned()),
        ]);
        let mut out = Vec::new();
        let mut err = Vec::new();
        let result = run_cli_update(
            &CliUpdateOptions {
                env: &env,
                package_root: &package,
                current_bin: None,
                home: Some(tmp.path()),
                cwd: tmp.path(),
                state_home: Some(&state),
                uid_override: None,
                fetch_override: Some(&fetch),
                spawn_override: Some(&spawn),
                skip_host_warnings: true,
                skip_delegated_setup: true,
            },
            &mut out,
            &mut err,
        );
        let stderr = String::from_utf8_lossy(&err);
        assert_eq!(result.exit_code, 0, "{view_script}\n{stderr}");
        let calls = calls.borrow();
        assert_eq!(
            calls
                .iter()
                .map(|args| args[0].as_str())
                .collect::<Vec<_>>(),
            ["view", "install"],
            "{view_script}"
        );
        assert_eq!(
            calls[1].last().map(String::as_str),
            Some(format!("@promptdriven/pdd@{installed}").as_str()),
            "{view_script}"
        );
        assert!(
            calls[1].iter().any(|arg| arg == "--include=optional"),
            "{view_script} from {current}"
        );
        assert_eq!(
            result.to_version.as_deref(),
            Some(installed),
            "{view_script}"
        );
    }
}

// A PyPI wheel runs the native binary, and doctor reports missing/old Node >= 22.16.0 clearly.
#[test]
fn doctor_on_pypi_native_install_reports_missing_or_old_node() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let cwd = tmp.path().join("work");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&cwd).unwrap();
    let pkg = tmp.path().join("venv/lib/python3.12/site-packages/pdd_cli");
    let native = pkg.join("_bin/pdd");
    write_fake_native_binary(&native, b"\x7fELF");
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PATH".to_string(),
        tmp.path().join("venv/bin").to_string_lossy().into_owned(),
    );
    env.insert("PDD_LAUNCHER".to_string(), "pypi-native".to_string());
    env.insert(
        "PDD_PACKAGE_ROOT".to_string(),
        pkg.to_string_lossy().into_owned(),
    );
    env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());
    for (node, expected_code) in [(None, "node-missing"), (Some("v18.19.0"), "node-too-old")] {
        let report = collect_doctor_report(&DoctorOptions {
            package_root: Some(&pkg),
            current_bin: Some(&native),
            cwd: &cwd,
            env: &env,
            home: Some(&home),
            json: true,
            check_login_shells: false,
            probe_timeout_ms: Some(1000),
            node_version: node,
            system_roots: Some(&[]),
            login_shells: Some(&[]),
            uid_override: None,
            spawn_override: None,
            hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
            cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
        });
        assert_eq!(report.checks.runtime.install_kind, "pypi", "{report:?}");
        assert_ne!(report.checks.runtime.status, "ok", "{report:?}");
        let text = format_doctor_report(&report, Some(&home.to_string_lossy()));
        assert!(text.contains("native binary"), "{text}");
        assert!(text.contains("22.16.0"), "{text}");
        assert!(
            report.findings.iter().any(|f| f.code == expected_code),
            "{node:?}: {:?}",
            report.findings
        );
    }
}

// An `omit=optional` npm config can leave the updated pdd without its platform package.
// pdd update asks for it, and if it is still missing it stops with the exact fix.
#[test]
fn npm_update_requires_the_platform_package_after_install() {
    use std::cell::RefCell;

    let (platform, binary) = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("linux", "x86_64") => ("linux-x64", "pdd"),
        ("linux", "aarch64") => ("linux-arm64", "pdd"),
        ("macos", "x86_64") => ("darwin-x64", "pdd"),
        ("macos", "aarch64") => ("darwin-arm64", "pdd"),
        _ => return,
    };
    for native_version in [Some("0.1.65"), Some("0.1.64"), None] {
        let tmp = tempdir().unwrap();
        let package = tmp.path().join("lib/node_modules/@promptdriven/pdd");
        fs::create_dir_all(&package).unwrap();
        let metadata = package.join("package.json");
        let write_version = |version: &str| {
            fs::write(
                &metadata,
                json!({"name": "@promptdriven/pdd", "version": version}).to_string(),
            )
            .unwrap();
        };
        write_version("0.1.64");
        let native_dir = package
            .join("node_modules/@promptdriven")
            .join(format!("pdd-{platform}"));
        let native_bin = native_dir.join("bin").join(binary);
        let write_native = |version: &str| {
            fs::create_dir_all(native_bin.parent().unwrap()).unwrap();
            fs::write(
                native_dir.join("package.json"),
                json!({"version": version}).to_string(),
            )
            .unwrap();
            test_executable::write_executable(&native_bin, "#!/bin/sh\nexit 0\n", 0o755);
        };
        write_native("0.1.64");

        let installs = RefCell::new(Vec::new());
        let fetch = |_: &str| Ok(json!([{"tag_name": "v0.1.65"}]));
        let spawn = |command: &str,
                     args: &[String],
                     cwd: &Path,
                     env: &BTreeMap<String, String>,
                     timeout| {
            assert_eq!(command, "npm");
            let script = match args[0].as_str() {
                "view" => "printf '%s\\n' '\"0.1.65\"'".to_string(),
                "install" => {
                    installs.borrow_mut().push(args.to_vec());
                    // npm replaces the package; with optional packages off it drops the native one.
                    fs::remove_dir_all(&native_dir).unwrap();
                    if let Some(version) = native_version {
                        write_native(version);
                    }
                    write_version("0.1.65");
                    "exit 0".into()
                }
                other => panic!("unexpected npm action {other}"),
            };
            run_direct_command("/bin/sh", &["-c".into(), script], cwd, env, timeout)
        };
        let state = tmp.path().join("state");
        let env = BTreeMap::from([
            ("HOME".into(), tmp.path().to_string_lossy().into_owned()),
            ("PDD_STATE_DIR".into(), state.to_string_lossy().into_owned()),
        ]);
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let result = run_cli_update(
            &CliUpdateOptions {
                env: &env,
                package_root: &package,
                current_bin: None,
                home: Some(tmp.path()),
                cwd: tmp.path(),
                state_home: Some(&state),
                uid_override: None,
                fetch_override: Some(&fetch),
                spawn_override: Some(&spawn),
                skip_host_warnings: true,
                skip_delegated_setup: true,
            },
            &mut out,
            &mut err,
        );
        let err = String::from_utf8(err).unwrap();
        let installs = installs.borrow();
        assert_eq!(installs.len(), 1, "{installs:?}");
        assert!(
            installs[0].iter().any(|a| a == "--include=optional"),
            "{installs:?}"
        );
        assert!(result.cli_updated);
        if native_version == Some("0.1.65") {
            assert_eq!(result.exit_code, 0, "{err}");
        } else {
            assert_eq!(result.exit_code, 1, "{err}");
            assert!(err.contains("native package is missing"), "{err}");
            assert!(
                err.contains("@promptdriven/pdd@0.1.65 --include=optional"),
                "{err}"
            );
        }
    }
}
