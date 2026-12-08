//! `pdd doctor` detection of stale `<!-- pdd:start -->` instruction blocks
//! (ENG-005 / upstream issue #3839).
//!
//! Doctor is read-only: every case here checks the report only and asserts the
//! instruction file is byte-for-byte unchanged.

use pdd_setup::doctor::{collect_doctor_report, format_doctor_report, DoctorOptions, DoctorReport};
use pdd_setup::project::PDD_BLOCK;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use tempfile::{tempdir, TempDir};

const STALE_BLOCK: &str =
    "<!-- pdd:start -->\nUse pdd-prompting and read RUNBOOK.md.\n<!-- pdd:end -->\n";

/// A temp repo root with a `.git` entry so root resolution never depends on an
/// ambient repository above the system temp directory.
fn repo_tempdir() -> TempDir {
    let dir = tempdir().unwrap();
    fs::create_dir(dir.path().join(".git")).unwrap();
    dir
}

fn doctor_at(cwd: &Path, home: &Path) -> DoctorReport {
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert("PATH".to_string(), String::new());
    env.insert("GH_TOKEN".to_string(), "gho_test".to_string());
    env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());
    collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: None,
        cwd,
        env: &env,
        home: Some(home),
        json: false,
        check_login_shells: false,
        probe_timeout_ms: Some(1_000),
        node_version: Some("22.20.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(None),
        spawn_override: None,
    })
}

fn instruction_findings(report: &DoctorReport) -> Vec<&pdd_setup::doctor::DoctorFinding> {
    report
        .findings
        .iter()
        .filter(|f| f.check == "instructions")
        .collect()
}

/// Returns false when the platform refuses to create a file symlink (for
/// example Windows without Developer Mode); the caller then skips that case.
fn try_symlink_file(target: &Path, link: &Path) -> bool {
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(target, link).is_ok()
    }
    #[cfg(windows)]
    {
        std::os::windows::fs::symlink_file(target, link).is_ok()
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = (target, link);
        false
    }
}

#[test]
fn current_valid_managed_block_is_clean() {
    let repo = repo_tempdir();
    let home = tempdir().unwrap();
    // Baseline before the file exists, so the comparison is meaningful.
    let baseline = doctor_at(repo.path(), home.path());
    fs::write(repo.path().join("AGENTS.md"), format!("{PDD_BLOCK}\n")).unwrap();

    let report = doctor_at(repo.path(), home.path());

    assert_eq!(report.checks.instructions.status, "ok");
    assert!(instruction_findings(&report).is_empty());
    assert_eq!(report.checks.instructions.files.len(), 1);
    assert_eq!(report.checks.instructions.files[0].status, "ok");
    assert_eq!(report.summary.issues, baseline.summary.issues);

    let text = format_doctor_report(&report, Some(&home.path().to_string_lossy()));
    assert!(text.contains("Instructions"), "{text}");
    assert!(text.contains("AGENTS.md block current"), "{text}");
}

#[test]
fn stale_block_reports_retired_skill_and_runbook_without_rewriting() {
    let repo = repo_tempdir();
    let home = tempdir().unwrap();
    let file = repo.path().join("AGENTS.md");
    let stale = format!("{STALE_BLOCK}Keep this line.\n");
    let baseline = doctor_at(repo.path(), home.path());
    fs::write(&file, &stale).unwrap();
    let report = doctor_at(repo.path(), home.path());

    assert_eq!(report.checks.instructions.status, "warn");
    assert_eq!(report.checks.instructions.remediations, vec!["pdd init"]);
    let findings = instruction_findings(&report);
    assert_eq!(findings.len(), 1);
    let finding = findings[0];
    assert_eq!(finding.severity, "warn");
    assert_eq!(finding.code, "instructions-stale");
    assert!(finding.message.contains("pdd-prompting"), "{finding:?}");
    assert!(finding.message.contains("RUNBOOK.md"), "{finding:?}");
    assert_eq!(finding.remediation.as_deref(), Some("pdd init"));
    assert!(finding
        .path
        .as_deref()
        .is_some_and(|p| p.ends_with("AGENTS.md")));

    // A warn finding is actionable: it counts toward issues and exit 1.
    assert_eq!(report.summary.issues, baseline.summary.issues + 1);
    assert_eq!(report.exit_code, 1);

    let text = format_doctor_report(&report, Some(&home.path().to_string_lossy()));
    assert!(text.contains("stale PDD block"), "{text}");
    assert!(text.contains("fix: pdd init"), "{text}");

    // Doctor never rewrites the instruction file.
    assert_eq!(fs::read_to_string(&file).unwrap(), stale);
}

#[test]
fn missing_managed_block_is_not_an_issue() {
    let repo = repo_tempdir();
    let home = tempdir().unwrap();
    fs::write(
        repo.path().join("AGENTS.md"),
        "# Team rules\nNo PDD block here.\n",
    )
    .unwrap();

    let report = doctor_at(repo.path(), home.path());

    assert_eq!(report.checks.instructions.status, "ok");
    assert!(report.checks.instructions.files.is_empty());
    assert!(instruction_findings(&report).is_empty());
}

#[test]
fn custom_block_is_not_flagged_for_differing_bytes() {
    let repo = repo_tempdir();
    let home = tempdir().unwrap();
    fs::write(
        repo.path().join("AGENTS.md"),
        "<!-- pdd:start -->\nAlways run cargo fmt before sending a patch.\n<!-- pdd:end -->\n",
    )
    .unwrap();

    let report = doctor_at(repo.path(), home.path());

    assert_eq!(report.checks.instructions.status, "ok");
    assert!(instruction_findings(&report).is_empty());
}

#[test]
fn text_outside_markers_is_not_inspected() {
    let repo = repo_tempdir();
    let home = tempdir().unwrap();
    fs::write(
        repo.path().join("AGENTS.md"),
        "# Team\nWe used pdd-feature and RUNBOOK.md years ago.\n<!-- pdd:start -->\nCurrent PDD guidance.\n<!-- pdd:end -->\n",
    )
    .unwrap();

    let report = doctor_at(repo.path(), home.path());

    assert_eq!(report.checks.instructions.status, "ok");
    assert!(instruction_findings(&report).is_empty());
}

#[test]
fn whole_token_matching_ignores_identifiers_and_other_filenames() {
    let repo = repo_tempdir();
    let home = tempdir().unwrap();
    fs::write(
        repo.path().join("AGENTS.md"),
        "<!-- pdd:start -->\n\
         Use pdd-feature-extra and pdd-checkup; see my-pdd-bug-tracker and RUNBOOK.mdx.\n\
         <!-- pdd:end -->\n",
    )
    .unwrap();

    let report = doctor_at(repo.path(), home.path());

    assert_eq!(report.checks.instructions.status, "ok");
    assert!(instruction_findings(&report).is_empty());
}

#[test]
fn file_at_exact_size_limit_is_still_inspected() {
    let repo = repo_tempdir();
    let home = tempdir().unwrap();
    let limit = 256 * 1024;
    let mut content = String::from(STALE_BLOCK);
    content.push_str(&"x".repeat(limit - content.len()));
    assert_eq!(content.len(), limit);
    fs::write(repo.path().join("AGENTS.md"), content).unwrap();

    let report = doctor_at(repo.path(), home.path());

    assert_eq!(report.checks.instructions.status, "warn");
    assert_eq!(instruction_findings(&report).len(), 1);
}

#[test]
fn malformed_or_duplicate_markers_are_ignored() {
    let repo = repo_tempdir();
    let home = tempdir().unwrap();
    let file = repo.path().join("AGENTS.md");
    for broken in [
        "<!-- pdd:start -->\npdd-prompting\n",
        "<!-- pdd:end -->\npdd-prompting\n<!-- pdd:start -->\n",
        "<!-- pdd:start -->\npdd-prompting\n<!-- pdd:end -->\n<!-- pdd:start -->\npdd-feature\n<!-- pdd:end -->\n",
    ] {
        fs::write(&file, broken).unwrap();
        let report = doctor_at(repo.path(), home.path());
        assert_eq!(report.checks.instructions.status, "ok", "{broken}");
        assert!(instruction_findings(&report).is_empty(), "{broken}");
    }
}

#[test]
fn crlf_block_is_inspected() {
    let repo = repo_tempdir();
    let home = tempdir().unwrap();
    fs::write(
        repo.path().join("AGENTS.md"),
        "<!-- pdd:start -->\r\nUse pdd-feature.\r\n<!-- pdd:end -->\r\n",
    )
    .unwrap();

    let report = doctor_at(repo.path(), home.path());

    assert_eq!(report.checks.instructions.status, "warn");
    let findings = instruction_findings(&report);
    assert_eq!(findings.len(), 1);
    assert!(findings[0].message.contains("pdd-feature"));
}

#[test]
fn claude_md_is_inspected_too() {
    let repo = repo_tempdir();
    let home = tempdir().unwrap();
    fs::write(repo.path().join("AGENTS.md"), format!("{PDD_BLOCK}\n")).unwrap();
    fs::write(
        repo.path().join("CLAUDE.md"),
        "<!-- pdd:start -->\nUse pdd-graph.\n<!-- pdd:end -->\n",
    )
    .unwrap();

    let report = doctor_at(repo.path(), home.path());

    assert_eq!(report.checks.instructions.status, "warn");
    let findings = instruction_findings(&report);
    assert_eq!(findings.len(), 1);
    assert!(
        findings[0].message.starts_with("CLAUDE.md:"),
        "{findings:?}"
    );
}

#[test]
fn json_report_exposes_the_instructions_check() {
    let repo = repo_tempdir();
    let home = tempdir().unwrap();
    fs::write(
        repo.path().join("AGENTS.md"),
        "<!-- pdd:start -->\nUse pdd-bug.\n<!-- pdd:end -->\n",
    )
    .unwrap();

    let report = doctor_at(repo.path(), home.path());
    let value = serde_json::to_value(&report).unwrap();

    assert_eq!(value["schema_version"], "pdd.doctor.v1");
    assert_eq!(value["checks"]["instructions"]["status"], "warn");
    assert_eq!(
        value["checks"]["instructions"]["files"][0]["stale"][0],
        "pdd-bug"
    );
    assert_eq!(
        value["checks"]["instructions"]["remediations"][0],
        "pdd init"
    );
}

#[test]
fn subdirectory_resolves_to_repository_root() {
    let repo = repo_tempdir();
    let home = tempdir().unwrap();
    fs::write(repo.path().join("AGENTS.md"), STALE_BLOCK).unwrap();
    let nested = repo.path().join("nested/deeper");
    fs::create_dir_all(&nested).unwrap();

    let report = doctor_at(&nested, home.path());

    let findings = instruction_findings(&report);
    assert_eq!(findings.len(), 1);
    assert!(findings[0]
        .path
        .as_deref()
        .is_some_and(|p| p.ends_with("AGENTS.md")));
}

#[test]
fn git_file_marks_the_repository_root_like_a_worktree() {
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    fs::write(repo.path().join(".git"), "gitdir: elsewhere\n").unwrap();
    fs::write(repo.path().join("AGENTS.md"), STALE_BLOCK).unwrap();
    let nested = repo.path().join("nested");
    fs::create_dir_all(&nested).unwrap();

    let report = doctor_at(&nested, home.path());

    assert_eq!(instruction_findings(&report).len(), 1);
}

#[test]
fn oversized_instruction_file_is_ignored() {
    let repo = repo_tempdir();
    let home = tempdir().unwrap();
    let mut content = String::from(STALE_BLOCK);
    content.push_str(&"x".repeat(256 * 1024));
    fs::write(repo.path().join("AGENTS.md"), content).unwrap();

    let report = doctor_at(repo.path(), home.path());

    assert_eq!(report.checks.instructions.status, "ok");
    assert!(report.checks.instructions.files.is_empty());
    assert!(instruction_findings(&report).is_empty());
}

#[test]
fn in_repo_symlink_is_read_once_after_canonical_dedupe() {
    let repo = repo_tempdir();
    let home = tempdir().unwrap();
    let real = repo.path().join("AGENTS.md");
    fs::write(&real, STALE_BLOCK).unwrap();
    if !try_symlink_file(&real, &repo.path().join("CLAUDE.md")) {
        eprintln!("skipping: platform refused to create a file symlink");
        return;
    }

    let report = doctor_at(repo.path(), home.path());

    assert_eq!(instruction_findings(&report).len(), 1);
    assert_eq!(report.checks.instructions.files.len(), 1);
}

#[test]
fn out_of_repo_symlink_is_skipped() {
    let repo = repo_tempdir();
    let home = tempdir().unwrap();
    let outside = tempdir().unwrap();
    let outside_file = outside.path().join("AGENTS.md");
    fs::write(&outside_file, STALE_BLOCK).unwrap();
    if !try_symlink_file(&outside_file, &repo.path().join("AGENTS.md")) {
        eprintln!("skipping: platform refused to create a file symlink");
        return;
    }

    let report = doctor_at(repo.path(), home.path());

    assert_eq!(report.checks.instructions.status, "ok");
    assert!(report.checks.instructions.files.is_empty());
    assert!(instruction_findings(&report).is_empty());
}
