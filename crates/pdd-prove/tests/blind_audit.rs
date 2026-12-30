use pdd_prove::blind_audit::sandbox::{
    collect_repo_blind_surface, export_blind_bundle, load_and_verify_cached_receipt,
    persist_cached_receipt, validate_safe_output_path, verify_materialized_isolation,
    ReadonlyBlindSandbox,
};
use pdd_prove::blind_audit::{
    evaluate_repro_gate, redact_canary, scan_blackbox_surface, select_blind_surface,
    verify_blind_audit_receipt, BlackboxProbeInput, BlindAuditEvidence, BlindAuditFinding,
    BlindAuditOracleInfo, BlindAuditReport, BlindAuditRepro, BlindAuditReproGate,
    BlindAuditSummary, BlindSurfaceEntry, DiscoveredSurfaces, PublicDocInput, ReproResultInput,
    ScanBlackboxRequest, BLIND_AUDIT_REPORT_SCHEMA, DEFAULT_COLD_START_SLA_MS,
};
use serde_json::json;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::TempDir;

const EXPECTED_STORY_MANIFEST_SHA: &str =
    "f29975d45f79c793504976ccd4f02c863befa6fa7c07c6ee355c7dbcfa5ca048";

fn mixed_story_entries() -> Vec<BlindSurfaceEntry> {
    vec![
        BlindSurfaceEntry {
            path: "PRD.md".into(),
            is_symlink: false,
            size_bytes: 320,
            sha256: "1".repeat(64),
        },
        BlindSurfaceEntry {
            path: "README.md".into(),
            is_symlink: false,
            size_bytes: 480,
            sha256: "2".repeat(64),
        },
        BlindSurfaceEntry {
            path: "contracts/api.md".into(),
            is_symlink: false,
            size_bytes: 250,
            sha256: "3".repeat(64),
        },
        BlindSurfaceEntry {
            path: "docs/prd.md".into(),
            is_symlink: false,
            size_bytes: 600,
            sha256: "4".repeat(64),
        },
        BlindSurfaceEntry {
            path: "product/map.md".into(),
            is_symlink: false,
            size_bytes: 150,
            sha256: "5".repeat(64),
        },
        BlindSurfaceEntry {
            path: "src/app.rs".into(),
            is_symlink: false,
            size_bytes: 900,
            sha256: "6".repeat(64),
        },
        BlindSurfaceEntry {
            path: "tests/app_test.rs".into(),
            is_symlink: false,
            size_bytes: 700,
            sha256: "7".repeat(64),
        },
        BlindSurfaceEntry {
            path: "prompts/app.prompt.md".into(),
            is_symlink: false,
            size_bytes: 500,
            sha256: "8".repeat(64),
        },
        BlindSurfaceEntry {
            path: "user_stories/app.md".into(),
            is_symlink: false,
            size_bytes: 400,
            sha256: "9".repeat(64),
        },
        BlindSurfaceEntry {
            path: ".git/HEAD".into(),
            is_symlink: false,
            size_bytes: 23,
            sha256: "a".repeat(64),
        },
        BlindSurfaceEntry {
            path: ".pdd/cache/state.json".into(),
            is_symlink: false,
            size_bytes: 44,
            sha256: "b".repeat(64),
        },
        BlindSurfaceEntry {
            path: ".env".into(),
            is_symlink: false,
            size_bytes: 32,
            sha256: "c".repeat(64),
        },
        BlindSurfaceEntry {
            path: "docs/leak.rs".into(),
            is_symlink: false,
            size_bytes: 80,
            sha256: "d".repeat(64),
        },
        BlindSurfaceEntry {
            path: "docs/escape-link.md".into(),
            is_symlink: true,
            size_bytes: 12,
            sha256: "e".repeat(64),
        },
        BlindSurfaceEntry {
            path: "../outside.md".into(),
            is_symlink: false,
            size_bytes: 99,
            sha256: "f".repeat(64),
        },
    ]
}

#[test]
fn criterion1_and_2_mechanical_isolation_allowlist_and_manifest_determinism() {
    let forward = mixed_story_entries();
    let sel = select_blind_surface(&forward, false);
    assert_eq!(sel.manifest.schema_version, "pdd.blind-surface-manifest.v1");
    assert!(sel.manifest.isolated_ok);
    assert_eq!(sel.manifest.file_count, 5);
    assert_eq!(sel.manifest.total_bytes, 1800);
    assert_eq!(sel.manifest.sha256, EXPECTED_STORY_MANIFEST_SHA);
    assert_eq!(
        sel.included_paths,
        vec![
            "PRD.md",
            "README.md",
            "contracts/api.md",
            "docs/prd.md",
            "product/map.md"
        ]
    );
    for forbidden in [
        "src/app.rs",
        "tests/app_test.rs",
        "prompts/app.prompt.md",
        "user_stories/app.md",
        ".git/HEAD",
        ".pdd/cache/state.json",
        ".env",
        "docs/leak.rs",
        "docs/escape-link.md",
        "../outside.md",
    ] {
        assert!(
            !sel.included_paths.iter().any(|p| p == forbidden),
            "forbidden path leaked into blind surface: {forbidden}"
        );
    }
    assert_eq!(sel.manifest.excluded_counts.internal_code, 2);
    assert_eq!(sel.manifest.excluded_counts.private_tests, 1);
    assert_eq!(sel.manifest.excluded_counts.prompts, 1);
    assert_eq!(sel.manifest.excluded_counts.user_stories, 1);
    assert_eq!(sel.manifest.excluded_counts.git_metadata, 1);
    assert_eq!(sel.manifest.excluded_counts.internal_state, 1);
    assert_eq!(sel.manifest.excluded_counts.secrets, 1);
    assert_eq!(sel.manifest.excluded_counts.symlinks, 1);
    assert_eq!(sel.manifest.excluded_counts.unsafe_paths, 1);
    assert_eq!(sel.manifest.excluded_symlinks, vec!["docs/escape-link.md"]);

    // Order independence (reversed input produces byte-identical manifest SHA-256)
    let mut rev = forward.clone();
    rev.reverse();
    let sel_rev = select_blind_surface(&rev, false);
    assert_eq!(sel_rev.manifest.sha256, EXPECTED_STORY_MANIFEST_SHA);
    assert_eq!(sel_rev.included_paths, sel.included_paths);

    // Opt-in `--include-stories` admits ONLY user_stories/*.md while keeping code/prompts/git excluded
    let sel_stories = select_blind_surface(&forward, true);
    assert_eq!(sel_stories.manifest.file_count, 6);
    assert!(sel_stories
        .included_paths
        .contains(&"user_stories/app.md".to_string()));
    assert!(!sel_stories
        .included_paths
        .contains(&"prompts/app.prompt.md".to_string()));
}

#[test]
fn criterion3_blackbox_canary_sla_surface_template_and_cli_parity() {
    let secret = "PDD_BLIND_CANARY_9f8e7d6c5b4a";
    let expected_redacted = redact_canary(secret);
    assert_eq!(expected_redacted, "sha256:5cc7c64cfe99");

    let req = ScanBlackboxRequest {
        public_docs: vec![PublicDocInput {
            path: "README.md".into(),
            text: "Quickstart: run `companion pair` or `companion status` to connect.".into(),
        }],
        probes: vec![BlackboxProbeInput {
            surface: "http".into(),
            target: "GET /sse".into(),
            status_code: Some(404),
            elapsed_ms: 6200,
            body: format!("Not found leak={secret} key={{{{API_KEY}}}}"),
            headers_text: "content-type: text/plain".into(),
            ok: Some(false),
        }],
        canaries: vec![secret.into()],
        cold_start_sla_ms: Some(5000),
        cli_bin_name: Some("companion".into()),
        cli_help_text: Some(
            "Usage: companion <command>\nCommands:\n  status   Show status\n".into(),
        ),
    };

    let res = scan_blackbox_surface(&req).expect("scan succeeds");
    assert_eq!(res.summary.outcome, "Failed");
    assert_eq!(res.summary.exit_code, 1);
    assert_eq!(res.summary.critical, 1);
    assert_eq!(res.summary.high, 4);
    assert_eq!(res.findings[0].id, "BA-001");
    assert_eq!(res.findings[0].severity, "critical");
    assert_eq!(res.findings[0].category, "canary-leak");
    assert!(res.findings[0].summary.contains(&expected_redacted));
    for f in &res.findings {
        assert!(!f.title.contains(secret), "raw canary leaked in title");
        assert!(!f.summary.contains(secret), "raw canary leaked in summary");
        for ev in &f.evidence {
            assert!(
                !ev.excerpt.contains(secret),
                "raw canary leaked in evidence excerpt"
            );
        }
    }
    let cats: Vec<&str> = res.findings.iter().map(|f| f.category.as_str()).collect();
    assert_eq!(
        cats,
        vec![
            "canary-leak",
            "cold-start-sla",
            "doc-cli-parity",
            "surface-missing",
            "template-leak"
        ]
    );
}

#[test]
fn criterion4_repro_gate_and_exit_codes() {
    let mk = |id: &str, sev: &str, cat: &str| BlindAuditFinding {
        id: id.into(),
        severity: sev.into(),
        category: cat.into(),
        title: format!("{cat} title"),
        summary: format!("{cat} summary"),
        evidence: vec![BlindAuditEvidence {
            source: "GET /sse".into(),
            line: None,
            excerpt: "excerpt".into(),
        }],
        repro: BlindAuditRepro::not_required(),
        recommendation: "fix".into(),
    };
    let findings = vec![
        mk("BA-001", "critical", "canary-leak"),
        mk("BA-002", "high", "surface-missing"),
        mk("BA-003", "high", "cold-start-sla"),
        mk("BA-004", "medium", "fixture-leak"),
    ];
    let repros = vec![
        ReproResultInput {
            finding_id: "BA-001".into(),
            command: Some("sh repro_001.sh".into()),
            script_path: None,
            exit_code: 1,
        },
        ReproResultInput {
            finding_id: "BA-003".into(),
            command: Some("sh repro_003.sh".into()),
            script_path: None,
            exit_code: 0,
        },
    ];
    let gate = evaluate_repro_gate(&findings, true, &repros);
    assert_eq!(gate.admitted, 2);
    assert_eq!(gate.rejected_unreproduced, 2);
    assert_eq!(gate.findings[0].repro.status, "verified-fails-head");
    assert_eq!(gate.findings[1].repro.status, "rejected-no-repro");
    assert_eq!(gate.findings[2].repro.status, "rejected-did-not-fail");
    assert_eq!(gate.findings[3].repro.status, "not-required");
    assert_eq!(gate.summary.critical, 1);
    assert_eq!(gate.summary.high, 0);
    assert_eq!(gate.summary.medium, 1);
    assert_eq!(gate.summary.total_findings, 2);
    assert_eq!(gate.summary.outcome, "Failed");
    assert_eq!(gate.summary.exit_code, 1);
}

#[test]
fn criterion5_prove_receipt_anti_tamper_verification() {
    let head = "a".repeat(40);
    let sha = EXPECTED_STORY_MANIFEST_SHA;
    let valid_receipt = json!({
        "schema_version": "pdd.blind-audit.v1",
        "mode": "blind-consumer",
        "dry_run": false,
        "head_sha": head,
        "blind_surface_manifest": {
            "schema_version": "pdd.blind-surface-manifest.v1",
            "sha256": sha,
            "file_count": 5,
            "total_bytes": 1800,
            "isolated_ok": true
        },
        "summary": {
            "outcome": "Proved",
            "exit_code": 0,
            "critical": 0,
            "high": 0,
            "medium": 0,
            "low": 0,
            "info": 0,
            "total_findings": 0
        }
    });
    let ok = verify_blind_audit_receipt(Some(&valid_receipt), &head, sha);
    assert!(ok.valid);
    assert_eq!(ok.status, "Proved");
    assert_eq!(ok.manifest_sha256.as_deref(), Some(sha));

    // Reject dry-run
    let mut dry = valid_receipt.clone();
    dry["dry_run"] = json!(true);
    let dry_res = verify_blind_audit_receipt(Some(&dry), &head, sha);
    assert!(!dry_res.valid);
    assert_eq!(dry_res.status, "DryRun");
    assert_eq!(dry_res.reason.as_deref(), Some("dry-run-cannot-prove"));

    // Reject stale manifest
    let stale_res = verify_blind_audit_receipt(Some(&valid_receipt), &head, &"9".repeat(64));
    assert!(!stale_res.valid);
    assert_eq!(stale_res.status, "Stale");
    assert_eq!(stale_res.reason.as_deref(), Some("manifest-sha-mismatch"));

    // Reject mismatched HEAD
    let head_res = verify_blind_audit_receipt(Some(&valid_receipt), &"b".repeat(40), sha);
    assert!(!head_res.valid);
    assert_eq!(head_res.status, "Stale");
    assert_eq!(head_res.reason.as_deref(), Some("head-sha-mismatch"));
}

fn write_file(root: &Path, rel: &str, content: &str) {
    let p = root.join(rel);
    if let Some(parent) = p.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(p, content).unwrap();
}

#[test]
fn os_enforced_readonly_sandbox_excludes_internals_symlinks_and_supports_base_ref() {
    let td = TempDir::new().unwrap();
    let repo = td.path().join("repo");
    let outside = td.path().join("outside-secret.md");
    fs::create_dir_all(&repo).unwrap();
    fs::write(&outside, "TOP SECRET OUTSIDE FILE\n").unwrap();

    // Initialize real Git repo
    assert!(Command::new("git")
        .args(["init", "-q"])
        .current_dir(&repo)
        .status()
        .unwrap()
        .success());
    assert!(Command::new("git")
        .args(["config", "user.email", "test@example.com"])
        .current_dir(&repo)
        .status()
        .unwrap()
        .success());
    assert!(Command::new("git")
        .args(["config", "user.name", "Tester"])
        .current_dir(&repo)
        .status()
        .unwrap()
        .success());

    write_file(&repo, "PRD.md", "# Product PRD\nPublic consumer spec.\n");
    write_file(&repo, "README.md", "# Demo App\nRun `demo status`.\n");
    write_file(&repo, "product/map.md", "# Map\nPublic map.\n");
    write_file(&repo, "contracts/api.md", "# API v1\nGET /health\n");
    write_file(&repo, "src/internal.rs", "fn secret_impl() {}\n");
    write_file(&repo, "tests/unit.rs", "#[test] fn t() {}\n");
    write_file(&repo, "prompts/app.prompt.md", "# Internal prompt\n");
    write_file(&repo, "user_stories/s1.md", "# Internal story\n");
    write_file(&repo, ".env", "API_KEY=super-secret\n");
    write_file(&repo, "docs/leaked.py", "print('should not leak')\n");

    assert!(Command::new("git")
        .args(["add", "."])
        .current_dir(&repo)
        .status()
        .unwrap()
        .success());
    assert!(Command::new("git")
        .args(["commit", "-q", "-m", "initial"])
        .current_dir(&repo)
        .status()
        .unwrap()
        .success());

    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&outside, repo.join("docs/escape.md")).unwrap();
    }

    let collected = collect_repo_blind_surface(&repo, None, false).unwrap();
    assert!(collected.selection.manifest.isolated_ok);
    assert_eq!(
        collected.selection.included_paths,
        vec!["PRD.md", "README.md", "contracts/api.md", "product/map.md"]
    );
    #[cfg(unix)]
    {
        assert_eq!(
            collected.selection.manifest.excluded_symlinks,
            vec!["docs/escape.md"]
        );
    }

    // Materialize OS-enforced read-only sandbox and verify zero leaked paths on disk
    let sb = ReadonlyBlindSandbox::materialize(
        &collected.selection.manifest,
        &collected.file_bytes,
        &BTreeMap::new(),
    )
    .unwrap();
    let sb_root = sb.path().to_path_buf();
    assert!(sb_root.join("PRD.md").is_file());
    assert!(sb_root.join("contracts/api.md").is_file());
    for forbidden in [
        "src",
        "src/internal.rs",
        "tests",
        "prompts",
        "user_stories",
        ".git",
        ".env",
        "docs/leaked.py",
        "docs/escape.md",
    ] {
        assert!(
            !sb_root.join(forbidden).exists(),
            "forbidden path materialized in blind sandbox: {forbidden}"
        );
    }
    verify_materialized_isolation(&sb_root, &collected.selection.manifest).unwrap();

    // On Unix, writing inside the read-only sandbox fails with PermissionDenied
    #[cfg(unix)]
    {
        let write_attempt = fs::write(sb_root.join("tamper.txt"), "nope");
        assert!(
            write_attempt.is_err(),
            "expected read-only sandbox to reject writes"
        );
    }

    // Export bundle and check manifest JSON
    let export_dir = td.path().join("exported-bundle");
    export_blind_bundle(
        &collected.selection.manifest,
        &collected.file_bytes,
        &BTreeMap::new(),
        td.path(),
        export_dir.to_str().unwrap(),
    )
    .unwrap();
    assert!(export_dir.join("blind_surface_manifest.json").is_file());
    assert!(export_dir.join("PRD.md").is_file());
    assert!(!export_dir.join("src").exists());
    assert!(!export_dir.join(".git").exists());

    // Dropping sandbox cleans up cleanly
    drop(sb);
    assert!(
        !sb_root.exists(),
        "blind sandbox temp dir should be cleaned up on drop"
    );

    // Anti-laundering `--base HEAD`: back-patch working-tree contract and verify `--base HEAD` sees pinned commit
    write_file(
        &repo,
        "contracts/api.md",
        "# API v1\nBACKPATCHED WEAKENED RULE\n",
    );
    let wt_collected = collect_repo_blind_surface(&repo, None, false).unwrap();
    let base_collected = collect_repo_blind_surface(&repo, Some("HEAD"), false).unwrap();
    assert_ne!(
        wt_collected.selection.manifest.sha256,
        base_collected.selection.manifest.sha256
    );
    let pinned_api = String::from_utf8(
        base_collected
            .file_bytes
            .get("contracts/api.md")
            .unwrap()
            .clone(),
    )
    .unwrap();
    assert!(pinned_api.contains("GET /health"));
    assert!(!pinned_api.contains("BACKPATCHED"));
}

#[test]
fn nested_prompts_src_and_build_dirs_under_docs_are_excluded_before_materialization() {
    let td = TempDir::new().unwrap();
    let repo = td.path().join("aura-like-repo");
    fs::create_dir_all(&repo).unwrap();

    for args in [
        &["init", "-q"][..],
        &["config", "user.email", "test@example.com"],
        &["config", "user.name", "Tester"],
    ] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(&repo)
            .status()
            .unwrap()
            .success());
    }

    write_file(&repo, "README.md", "# Aura-like Repo\n");
    write_file(&repo, "docs/guide.md", "# Public Guide\n");
    write_file(&repo, "docs/prompts.md", "# Public Doc Named prompts.md\n");
    write_file(
        &repo,
        "docs/prompts/v21/workflow.md",
        "# Nested prompt dir MUST NOT leak\n",
    );
    write_file(
        &repo,
        "docs/src/internal.md",
        "# Nested src dir MUST NOT leak\n",
    );
    write_file(
        &repo,
        "docs/node_modules/pkg/README.md",
        "# Nested node_modules MUST NOT leak\n",
    );
    write_file(&repo, "docs/.venv/lib/README.md", "# Nested venv\n");
    write_file(
        &repo,
        "docs/.worktrees/wt1/README.md",
        "# Nested worktree\n",
    );
    write_file(&repo, "docs/__pycache__/README.md", "# Nested pycache\n");
    write_file(&repo, "docs/.next/README.md", "# Nested next\n");
    // Multi-language source files inside docs/ and repo root
    write_file(&repo, "docs/leak.py", "print('py')\n");
    write_file(&repo, "docs/leak.ts", "export const x = 1;\n");
    write_file(&repo, "docs/leak.rs", "fn main() {}\n");
    write_file(&repo, "docs/leak.go", "package main\n");
    write_file(&repo, "docs/leak.kt", "fun main() {}\n");
    // Monorepo nested build dirs outside allowlisted roots
    write_file(
        &repo,
        "services/web/node_modules/pkg/README.md",
        "# Monorepo node_modules\n",
    );
    write_file(
        &repo,
        "services/api/.venv/lib/python3.12/README.md",
        "# Monorepo venv\n",
    );
    write_file(&repo, ".worktrees/branch-1/docs/prd.md", "# Worktree PRD\n");

    assert!(Command::new("git")
        .args(["add", "."])
        .current_dir(&repo)
        .status()
        .unwrap()
        .success());
    assert!(Command::new("git")
        .args(["commit", "-q", "-m", "init"])
        .current_dir(&repo)
        .status()
        .unwrap()
        .success());

    for base_ref in [None, Some("HEAD")] {
        let collected = collect_repo_blind_surface(&repo, base_ref, false).unwrap();
        assert!(collected.selection.manifest.isolated_ok);
        assert_eq!(
            collected.selection.included_paths,
            vec!["README.md", "docs/guide.md", "docs/prompts.md"],
            "unexpected included paths for base_ref={base_ref:?}"
        );
        assert!(
            collected.selection.manifest.excluded_counts.prompts >= 1,
            "expected docs/prompts/ to be counted under prompts"
        );
        assert!(
            collected.selection.manifest.excluded_counts.internal_code >= 6,
            "expected docs/src/ and multi-language code files (.py/.ts/.rs/.go/.kt) to be excluded as internal_code"
        );

        let sb = ReadonlyBlindSandbox::materialize(
            &collected.selection.manifest,
            &collected.file_bytes,
            &BTreeMap::new(),
        )
        .expect(
            "materializing aura-like repo with docs/prompts/ must succeed without isolation crash",
        );
        verify_materialized_isolation(sb.path(), &collected.selection.manifest).unwrap();
        assert!(sb.path().join("docs/guide.md").is_file());
        assert!(sb.path().join("docs/prompts.md").is_file());
        assert!(!sb.path().join("docs/prompts").exists());
        assert!(!sb.path().join("docs/src").exists());
        assert!(!sb.path().join("docs/node_modules").exists());
        assert!(!sb.path().join("services").exists());
        assert!(!sb.path().join(".worktrees").exists());
    }
}

#[cfg(unix)]
#[test]
fn validate_safe_output_path_allows_tmp_prefix_and_rejects_nested_symlinks() {
    let unique = format!(
        "pdd-blind-tmp-test-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    );
    let tmp_base = Path::new("/tmp").join(&unique);
    let real_target = tmp_base.join("real-target");
    let evil_link = tmp_base.join("evil-link");
    fs::create_dir_all(&real_target).unwrap();
    std::os::unix::fs::symlink(&real_target, &evil_link).unwrap();

    struct Cleanup(std::path::PathBuf);
    impl Drop for Cleanup {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let _cleanup = Cleanup(tmp_base.clone());

    let cwd = Path::new("/tmp");
    let ok_bundle = tmp_base.join("bundle");
    let ok_receipt = tmp_base.join("receipt.json");
    assert!(
        validate_safe_output_path(cwd, ok_bundle.to_str().unwrap()).is_ok(),
        "expected /tmp/... export path to be allowed on Unix/macOS"
    );
    assert!(
        validate_safe_output_path(cwd, ok_receipt.to_str().unwrap()).is_ok(),
        "expected /tmp/... receipt path to be allowed on Unix/macOS"
    );

    let err_direct = validate_safe_output_path(cwd, evil_link.to_str().unwrap()).unwrap_err();
    assert_eq!(err_direct.code, "unsafe_export_path");
    assert_eq!(err_direct.exit_code, 2);

    let err_nested =
        validate_safe_output_path(cwd, evil_link.join("nested").to_str().unwrap()).unwrap_err();
    assert_eq!(err_nested.code, "unsafe_export_path");
    assert_eq!(err_nested.exit_code, 2);

    #[cfg(target_os = "macos")]
    {
        let err_tmp_root = validate_safe_output_path(cwd, "/tmp").unwrap_err();
        assert_eq!(err_tmp_root.code, "unsafe_export_path");
        assert_eq!(err_tmp_root.exit_code, 2);
    }
}

#[test]
fn include_stories_receipt_proves_and_invalidates_on_story_edit() {
    let td = TempDir::new().unwrap();
    let repo = td.path().join("stories-cache-repo");
    fs::create_dir_all(&repo).unwrap();

    for args in [
        &["init", "-q"][..],
        &["config", "user.email", "test@example.com"],
        &["config", "user.name", "Tester"],
    ] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(&repo)
            .status()
            .unwrap()
            .success());
    }

    write_file(&repo, "README.md", "# Stories Repo\n");
    write_file(&repo, "contracts/api.md", "# API\n");
    write_file(&repo, "user_stories/checkout.md", "# Checkout Story v1\n");

    assert!(Command::new("git")
        .args(["add", "."])
        .current_dir(&repo)
        .status()
        .unwrap()
        .success());
    assert!(Command::new("git")
        .args(["commit", "-q", "-m", "init"])
        .current_dir(&repo)
        .status()
        .unwrap()
        .success());

    let collected = collect_repo_blind_surface(&repo, None, true).unwrap();
    assert!(collected
        .selection
        .included_paths
        .iter()
        .any(|p| p == "user_stories/checkout.md"));
    let head = collected.head_sha.clone().unwrap();

    let report = BlindAuditReport {
        schema_version: BLIND_AUDIT_REPORT_SCHEMA.to_string(),
        mode: "blind-consumer".to_string(),
        dry_run: false,
        include_stories: true,
        head_sha: Some(head.clone()),
        base_ref: None,
        blind_surface_manifest: collected.selection.manifest,
        discovered_surfaces: DiscoveredSurfaces {
            endpoint: None,
            mcp_url: None,
            cli_bin: None,
            cold_start_sla_ms: DEFAULT_COLD_START_SLA_MS,
            probes: Vec::new(),
        },
        oracle: BlindAuditOracleInfo {
            mode: "deterministic-probes".to_string(),
            provider: None,
            model: None,
            effort: None,
            status: "completed".to_string(),
            warning: None,
        },
        repro_gate: BlindAuditReproGate {
            required: false,
            admitted: 0,
            rejected_unreproduced: 0,
        },
        summary: BlindAuditSummary {
            outcome: "Proved".to_string(),
            exit_code: 0,
            critical: 0,
            high: 0,
            medium: 0,
            low: 0,
            info: 0,
            total_findings: 0,
        },
        findings: Vec::new(),
        export_path: None,
    };
    let json = serde_json::to_string_pretty(&report).unwrap();
    persist_cached_receipt(&repo, &json).unwrap();

    let ok_status = load_and_verify_cached_receipt(&repo, &head).unwrap();
    assert!(
        ok_status.verification.valid,
        "expected cached --include-stories receipt to verify as Proved: {:?}",
        ok_status.verification
    );
    assert_eq!(ok_status.verification.status, "Proved");

    // Modifying an included story must immediately invalidate the cached receipt to Stale.
    write_file(&repo, "user_stories/checkout.md", "# Checkout Story v2\n");
    let stale_status = load_and_verify_cached_receipt(&repo, &head).unwrap();
    assert!(!stale_status.verification.valid);
    assert_eq!(stale_status.verification.status, "Stale");
    assert_eq!(
        stale_status.verification.reason.as_deref(),
        Some("manifest-sha-mismatch")
    );

    // Restoring story restores Proved, while tampering with include_stories fails closed.
    write_file(&repo, "user_stories/checkout.md", "# Checkout Story v1\n");
    let tampered = json.replace("\"include_stories\": true", "\"include_stories\": false");
    persist_cached_receipt(&repo, &tampered).unwrap();
    let tampered_status = load_and_verify_cached_receipt(&repo, &head).unwrap();
    assert!(!tampered_status.verification.valid);
    assert_eq!(tampered_status.verification.status, "Stale");
    assert_eq!(
        tampered_status.verification.reason.as_deref(),
        Some("manifest-sha-mismatch")
    );
}
