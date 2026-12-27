//! Regression tests for P0-3, P0-6, and P1-2 fixes in `pdd-setup`.

use pdd_setup::doctor::{collect_doctor_report, format_doctor_report, DoctorOptions};
use pdd_setup::install::path_diag::path_diagnostic;
use pdd_setup::install::update::{check_cli_update, run_cli_update, CliUpdateOptions};
use pdd_setup::skills::BUNDLED_VERSION;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use tempfile::tempdir;

#[cfg(unix)]
#[path = "../../test-support/executable.rs"]
mod test_executable;

#[cfg(unix)]
fn write_fake_native_binary(path: &Path) {
    let mut bytes = b"\x7fELF".to_vec();
    bytes.extend_from_slice(&[0u8; 64]);
    test_executable::write_executable(path, bytes, 0o755);
}

#[cfg(not(unix))]
fn write_fake_native_binary(path: &Path) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    let mut bytes = b"MZ\0\0".to_vec();
    bytes.extend_from_slice(&[0u8; 64]);
    fs::write(path, bytes).unwrap();
}

#[test]
fn p0_3_doctor_is_read_only_and_dedupes_setup_yes_across_skills_and_mcp() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let cwd = tmp.path().join("repo");
    fs::create_dir_all(&cwd).unwrap();

    // Simulate a 0.1.68 -> 0.2.0 state:
    // - ~/.agents/skills has retired pdd-autopilot (marked) and lacks /autopilot
    // - ~/.claude.json exists (claude detected), ~/.claude/skills missing (skills-missing)
    // - ~/.codex/config.toml has stale MCP entry pointing to a nonexistent binary (mcp-stale)
    let retired_dir = home.join(".agents/skills/pdd-autopilot");
    fs::create_dir_all(&retired_dir).unwrap();
    fs::write(
        retired_dir.join("SKILL.md"),
        "---\nname: pdd-autopilot\nmetadata:\n  pdd-skills: 0.2.0\n---\n",
    )
    .unwrap();
    fs::write(
        retired_dir.join(".pdd-skill.json"),
        json!({"version": "0.2.0", "digest": "abc"}).to_string(),
    )
    .unwrap();

    let codex_cfg = home.join(".codex/config.toml");
    fs::create_dir_all(codex_cfg.parent().unwrap()).unwrap();
    let codex_raw = "[mcp_servers.pdd]\ncommand = \"/nonexistent/old/pdd\"\nargs = [\"mcp\"]\n";
    fs::write(&codex_cfg, codex_raw).unwrap();

    let claude_cfg = home.join(".claude.json");
    let claude_raw = json!({
        "mcpServers": {
            "pdd": { "type": "stdio", "command": "/nonexistent/old/pdd", "args": ["mcp"] }
        }
    })
    .to_string();
    fs::write(&claude_cfg, &claude_raw).unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert("PATH".to_string(), String::new());
    env.insert("GH_TOKEN".to_string(), "gho_test_placeholder".to_string());

    let report = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: None,
        cwd: &cwd,
        env: &env,
        home: Some(&home),
        json: false,
        check_login_shells: false,
        probe_timeout_ms: Some(1_000),
        node_version: Some("22.20.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(None),
        spawn_override: None,
        hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
        cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
    });

    assert_eq!(report.exit_code, 1);
    // Doctor MUST stay strictly read-only.
    assert!(
        retired_dir.exists(),
        "doctor must never remove retired dirs"
    );
    assert!(
        !home.join(".claude/skills").exists(),
        "doctor must never create skill dirs"
    );
    assert_eq!(fs::read_to_string(&codex_cfg).unwrap(), codex_raw);
    assert_eq!(fs::read_to_string(&claude_cfg).unwrap(), claude_raw);

    // Findings include skills-missing, skills-retired, and mcp-stale, all remediated by "pdd setup --yes".
    for code in ["skills-missing", "skills-retired", "mcp-stale"] {
        let matching: Vec<_> = report.findings.iter().filter(|f| f.code == code).collect();
        assert!(!matching.is_empty(), "expected finding code {code}");
        for finding in matching {
            assert_eq!(
                finding.remediation.as_deref(),
                Some("pdd setup --yes"),
                "finding {code} should recommend `pdd setup --yes`"
            );
        }
    }

    // Top-level remediations dedupe cleanly to the single `"pdd setup --yes"` command.
    assert_eq!(report.remediations, vec!["pdd setup --yes".to_string()]);

    // Rendered text also shows `fix: pdd setup --yes` exactly once.
    let rendered = format_doctor_report(&report, Some(&home.to_string_lossy()));
    let fix_lines = rendered
        .lines()
        .filter(|line| line.trim() == "fix: pdd setup --yes")
        .count();
    assert_eq!(fix_lines, 1, "{rendered}");
}

#[test]
fn p1_2_update_refuses_homebrew_cellar_cargo_bin_and_checkout_target_paths() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    fs::create_dir_all(&home).unwrap();

    let cellar_bin = tmp.path().join("opt/homebrew/Cellar/pdd/0.2.0/bin/pdd");
    write_fake_native_binary(&cellar_bin);

    let cargo_bin = home.join(".cargo/bin/pdd");
    write_fake_native_binary(&cargo_bin);

    let checkout_repo = tmp.path().join("dev/pdd-repo");
    fs::create_dir_all(checkout_repo.join(".git")).unwrap();
    let target_bin = checkout_repo.join("target/release/pdd");
    write_fake_native_binary(&target_bin);

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());

    let fetch_fail_if_called = |_: &str| -> Result<Value, String> {
        panic!("refused install paths must never query GitHub releases");
    };

    let cases: [(&Path, &str, &str); 3] = [
        (&cellar_bin, "Homebrew installation", "brew upgrade pdd"),
        (&cargo_bin, "Cargo installation", "cargo install"),
        (&target_bin, "Git checkout", "cargo build --release"),
    ];

    for (bin_path, expected_label, expected_fix) in cases {
        let pkg_root = bin_path.parent().unwrap();
        for is_check in [false, true] {
            let mut out = Vec::new();
            let mut err = Vec::new();
            let opts = CliUpdateOptions {
                env: &env,
                package_root: pkg_root,
                current_bin: Some(bin_path),
                home: Some(&home),
                cwd: tmp.path(),
                state_home: Some(&tmp.path().join("state")),
                uid_override: None,
                fetch_override: Some(&fetch_fail_if_called),
                spawn_override: None,
                skip_host_warnings: true,
                skip_delegated_setup: true,
            };
            let res = if is_check {
                check_cli_update(&opts, &mut out, &mut err)
            } else {
                run_cli_update(&opts, &mut out, &mut err)
            };
            let stderr = String::from_utf8_lossy(&err);
            assert_eq!(
                res.exit_code,
                1,
                "bin={} check={is_check} stderr={stderr}",
                bin_path.display()
            );
            assert!(
                stderr.contains(expected_label),
                "expected {expected_label} in stderr for {}: {stderr}",
                bin_path.display()
            );
            assert!(
                stderr.contains(expected_fix),
                "expected {expected_fix} in stderr for {}: {stderr}",
                bin_path.display()
            );
        }

        // Also test when current_bin is None and package_root points directly to the dir containing `pdd`.
        let mut out = Vec::new();
        let mut err = Vec::new();
        let res = run_cli_update(
            &CliUpdateOptions {
                env: &env,
                package_root: pkg_root,
                current_bin: None,
                home: Some(&home),
                cwd: tmp.path(),
                state_home: Some(&tmp.path().join("state")),
                uid_override: None,
                fetch_override: Some(&fetch_fail_if_called),
                spawn_override: None,
                skip_host_warnings: true,
                skip_delegated_setup: true,
            },
            &mut out,
            &mut err,
        );
        let stderr = String::from_utf8_lossy(&err);
        assert_eq!(
            res.exit_code,
            1,
            "package_root={} stderr={stderr}",
            pkg_root.display()
        );
        assert!(
            stderr.contains(expected_label),
            "expected {expected_label} via package_root: {stderr}"
        );
    }
}

#[test]
fn p0_6_path_diagnostic_reads_case_insensitive_path_env() {
    let tmp = tempdir().unwrap();
    let bin_dir = tmp.path().join("bin");
    let pdd_bin = bin_dir.join(if cfg!(windows) { "pdd.exe" } else { "pdd" });
    write_fake_native_binary(&pdd_bin);

    let mut env = BTreeMap::new();
    env.insert("Path".to_string(), bin_dir.to_string_lossy().into_owned());
    let warnings = path_diagnostic(None, Some(&pdd_bin), tmp.path(), &env, "setup");
    assert!(
        warnings.is_empty(),
        "case-insensitive Path containing current pdd should report no conflict: {warnings:?} (v{BUNDLED_VERSION})"
    );
}
