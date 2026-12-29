use pdd_infra::cli_version::current_cli_version;
use pdd_setup::doctor::{collect_doctor_report, format_doctor_report, DoctorOptions};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use tempfile::TempDir;

fn base_env(home: &Path) -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert("PATH".to_string(), String::new());
    env.insert("GH_TOKEN".to_string(), "test-placeholder".to_string());
    env
}

fn setup_healthy_home(home: &Path) {
    // Install a current marked pdd skill so skills check passes cleanly.
    let skill_dir = home.join(".agents/skills/pdd");
    fs::create_dir_all(&skill_dir).unwrap();
    let ver = current_cli_version();
    fs::write(
        skill_dir.join("SKILL.md"),
        format!("---\nname: pdd\nmetadata:\n  pdd-skills: {ver}\n---\n"),
    )
    .unwrap();
    fs::write(
        skill_dir.join(".pdd-skill.json"),
        format!(r#"{{"version":"{ver}"}}"#),
    )
    .unwrap();
}

fn run_doctor_in(
    cwd: &Path,
    home: &Path,
    env: &BTreeMap<String, String>,
) -> pdd_setup::doctor::DoctorReport {
    collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: None,
        cwd,
        env,
        home: Some(home),
        json: true,
        check_login_shells: false,
        probe_timeout_ms: Some(1_000),
        node_version: Some("22.16.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(None),
        spawn_override: None,
        hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
        cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
    })
}

#[test]
fn doctor_reports_rust_runtime_engine_and_unconstrained_when_no_pin() {
    let tmp = TempDir::new().unwrap();
    let home = tmp.path().join("home");
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&repo).unwrap();
    setup_healthy_home(&home);
    let env = base_env(&home);

    let report = run_doctor_in(&repo, &home, &env);
    assert_eq!(report.runtime_engine, "rust");
    assert_eq!(report.checks.runtime.runtime_engine, "rust");
    assert_eq!(report.checks.version_pin.status, "ok");
    assert!(!report.checks.version_pin.version_drift);
    assert_eq!(report.checks.version_pin.cli_version, None);
    assert_eq!(report.checks.version_pin.min_cli_version, None);

    let json = serde_json::to_value(&report).unwrap();
    assert_eq!(json["runtime_engine"], "rust");
    assert_eq!(json["checks"]["runtime"]["runtime_engine"], "rust");
    assert_eq!(json["checks"]["version_pin"]["version_drift"], false);
}

#[test]
fn doctor_reports_ok_on_matching_pin_and_warn_on_drift_and_malformed() {
    let tmp = TempDir::new().unwrap();
    let home = tmp.path().join("home");
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&repo).unwrap();
    setup_healthy_home(&home);
    let env = base_env(&home);
    let ver = current_cli_version();

    // 1. Matching pin
    fs::write(
        repo.join("pdd.json"),
        format!(r#"{{"cli_version":"^{ver}","min_cli_version":"0.1.0"}}"#),
    )
    .unwrap();
    let ok_report = run_doctor_in(&repo, &home, &env);
    assert_eq!(ok_report.checks.version_pin.status, "ok");
    assert!(!ok_report.checks.version_pin.version_drift);
    assert_eq!(
        ok_report.checks.version_pin.cli_version.as_deref(),
        Some(format!("^{ver}").as_str())
    );
    assert_eq!(
        ok_report.checks.version_pin.min_cli_version.as_deref(),
        Some("0.1.0")
    );
    let ok_text = format_doctor_report(&ok_report, Some(&home.to_string_lossy()));
    assert!(ok_text.contains("✓ Version pin"), "{ok_text}");

    // 2. Drifted min_cli_version
    fs::write(repo.join("pdd.json"), r#"{"min_cli_version":"99.0.0"}"#).unwrap();
    let drift_report = run_doctor_in(&repo, &home, &env);
    assert_eq!(drift_report.exit_code, 1);
    assert_eq!(drift_report.checks.version_pin.status, "warn");
    assert!(drift_report.checks.version_pin.version_drift);
    assert_eq!(
        drift_report.checks.version_pin.min_cli_version.as_deref(),
        Some("99.0.0")
    );
    assert!(drift_report
        .findings
        .iter()
        .any(|f| f.check == "version_pin"
            && f.code == "cli-version-drift"
            && f.severity == "warn"));
    let drift_text = format_doctor_report(&drift_report, Some(&home.to_string_lossy()));
    assert!(drift_text.contains("⚠ Version pin"), "{drift_text}");
    assert!(drift_text.contains(ver), "{drift_text}");
    assert!(drift_text.contains("99.0.0"), "{drift_text}");
    assert!(drift_text.contains("fix:"), "{drift_text}");

    // 3. Exact pin mismatch suggests exact version
    fs::write(repo.join("pdd.json"), r#"{"cli_version":"0.1.0"}"#).unwrap();
    let exact_report = run_doctor_in(&repo, &home, &env);
    assert_eq!(exact_report.exit_code, 1);
    assert!(exact_report.checks.version_pin.version_drift);
    assert!(exact_report
        .checks
        .version_pin
        .remediation
        .as_deref()
        .unwrap_or("")
        .contains("@promptdriven/pdd@0.1.0"));

    // 4. Malformed constraint
    fs::write(repo.join("pdd.json"), r#"{"cli_version":">=not-a-semver"}"#).unwrap();
    let bad_report = run_doctor_in(&repo, &home, &env);
    assert_eq!(bad_report.exit_code, 1);
    assert_eq!(bad_report.checks.version_pin.status, "warn");
    assert!(!bad_report.checks.version_pin.version_drift);
    assert!(bad_report.findings.iter().any(|f| {
        f.check == "version_pin"
            && f.code == "invalid-cli-version-constraint"
            && f.severity == "warn"
    }));
}
