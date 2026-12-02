use pdd_autopilot::breaker::{
    check_post_merge_health, clear_breaker_state, read_breaker_state, trip_circuit_breaker,
    PostMergeHealthInput,
};
use pdd_autopilot::claims::{GhApiError, GhClient};
use pdd_autopilot::merge_gate::{
    evaluate_merge_gate, execute_merge_gate, match_protected_paths, BreakItReceipt,
    EvaluateMergeGateInput, ExecuteMergeGateInput, GateReceipts, ReviewReceipt,
};
use pdd_autopilot::verify_gate::{
    detect_build_script_edits, detect_repo_test_command, parse_safe_command, run_verify_gate,
    verify_receipt_matches_head, RunVerifyGateOptions, VerifyCheckEntry, VerifyReceipt,
};
use pdd_autopilot::workflow::{
    parse_yaml_frontmatter, read_bundled_playbook, validate_workflow_config, WorkflowConfig,
};
use serde_json::{json, Value};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::TempDir;

fn run_git(dir: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .args(args)
        .current_dir(dir)
        .env("GIT_AUTHOR_NAME", "Tester")
        .env("GIT_AUTHOR_EMAIL", "tester@example.com")
        .env("GIT_COMMITTER_NAME", "Tester")
        .env("GIT_COMMITTER_EMAIL", "tester@example.com")
        .output()
        .expect("git spawn");
    assert!(
        out.status.success(),
        "git {:?} failed: {}",
        args,
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn make_config(mode: &str, verify_cmd: &str) -> WorkflowConfig {
    let md = read_bundled_playbook("WORKFLOW.md")
        .unwrap()
        .replace("mode: observe", &format!("mode: {mode}"))
        .replace(
            "verify_command: \"\"",
            &format!("verify_command: \"{verify_cmd}\""),
        )
        .replace("merge_strategy: merge-queue", "merge_strategy: squash");
    let (fm, _) = parse_yaml_frontmatter(&md).unwrap();
    validate_workflow_config(&fm).unwrap()
}

fn sha(ch: char) -> String {
    std::iter::repeat_n(ch, 40).collect()
}

#[test]
fn verify_gate_script_detection_command_parser_and_git_repo_checks() {
    // Untrusted script edits detected
    let chk = detect_build_script_edits(&[
        "src/lib.rs".into(),
        "package.json".into(),
        ".github/workflows/ci.yml".into(),
    ]);
    assert!(chk.has_untrusted_script_edits);
    assert_eq!(chk.matched_files.len(), 2);

    let safe = detect_build_script_edits(&["src/app.rs".into(), "tests/unit.rs".into()]);
    assert!(!safe.has_untrusted_script_edits);

    // Safe command parser allows clean commands + safe env overrides, rejects shell injection
    let parsed = parse_safe_command("PYTHONPATH=src pytest -q tests/foo.py").expect("safe cmd");
    assert_eq!(parsed.bin, "pytest");
    assert_eq!(
        parsed.env_overrides.get("PYTHONPATH").map(String::as_str),
        Some("src")
    );
    assert!(parse_safe_command("npm test; rm -rf /").is_err());
    assert!(parse_safe_command("npm test | cat").is_err());
    assert!(parse_safe_command("LD_PRELOAD=/tmp/x.so pytest").is_err());

    // detect_repo_test_command detects Cargo / Node / Go / Python
    let td = TempDir::new().unwrap();
    fs::write(td.path().join("Cargo.toml"), "[package]\nname=\"x\"\n").unwrap();
    assert_eq!(
        detect_repo_test_command(td.path()).as_deref(),
        Some("cargo test")
    );
    fs::remove_file(td.path().join("Cargo.toml")).unwrap();
    fs::write(td.path().join("go.mod"), "module x\n").unwrap();
    assert_eq!(
        detect_repo_test_command(td.path()).as_deref(),
        Some("go test ./...")
    );

    // Real git repo verify gate tests
    let tmp = TempDir::new().unwrap();
    let origin = tmp.path().join("origin.git");
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&origin).unwrap();
    fs::create_dir_all(&repo).unwrap();
    run_git(&origin, &["init", "--bare", "-b", "main"]);
    run_git(&repo, &["init", "-b", "main"]);
    run_git(
        &repo,
        &["remote", "add", "origin", origin.to_str().unwrap()],
    );
    fs::write(repo.join("app.txt"), "v1\n").unwrap();
    run_git(&repo, &["add", "."]);
    run_git(&repo, &["commit", "-m", "init"]);
    run_git(&repo, &["push", "-u", "origin", "main"]);

    run_git(&repo, &["checkout", "-b", "pdd/issue-5"]);
    fs::write(repo.join("app.txt"), "v2\n").unwrap();
    run_git(&repo, &["add", "."]);
    run_git(&repo, &["commit", "-m", "fix app"]);
    let head = run_git(&repo, &["rev-parse", "HEAD"]);

    let cfg = make_config("observe", "true");
    let mut env = BTreeMap::new();
    env.insert(
        "PATH".to_string(),
        std::env::var("PATH").unwrap_or_default(),
    );

    // Clean pass
    let r_ok = run_verify_gate(&RunVerifyGateOptions {
        worktree_path: &repo,
        base_ref: Some("main"),
        expected_head_sha: &head,
        config: &cfg,
        pdd_bin: None,
        review_before_exec_approved: false,
        run_pdd_test: Some(false),
        run_pdd_prove: Some(false),
        timeout_ms: Some(15_000),
        env: &env,
        base_worktree_path: None,
        now_override_ms: Some(1_700_000_000_000),
    });
    assert!(r_ok.passed, "verify failed: {:?}", r_ok.checks);
    assert!(verify_receipt_matches_head(&r_ok, &head).is_ok());
    assert!(verify_receipt_matches_head(&r_ok, &sha('f')).is_err());

    // Wrong HEAD SHA fails
    let r_sha = run_verify_gate(&RunVerifyGateOptions {
        worktree_path: &repo,
        base_ref: Some("main"),
        expected_head_sha: &sha('b'),
        config: &cfg,
        pdd_bin: None,
        review_before_exec_approved: false,
        run_pdd_test: Some(false),
        run_pdd_prove: Some(false),
        timeout_ms: Some(15_000),
        env: &env,
        base_worktree_path: None,
        now_override_ms: Some(1_700_000_000_000),
    });
    assert!(!r_sha.passed);

    // Dirty tree fails
    fs::write(repo.join("untracked.tmp"), "dirty").unwrap();
    let r_dirty = run_verify_gate(&RunVerifyGateOptions {
        worktree_path: &repo,
        base_ref: Some("main"),
        expected_head_sha: &head,
        config: &cfg,
        pdd_bin: None,
        review_before_exec_approved: false,
        run_pdd_test: Some(false),
        run_pdd_prove: Some(false),
        timeout_ms: Some(15_000),
        env: &env,
        base_worktree_path: None,
        now_override_ms: Some(1_700_000_000_000),
    });
    assert!(!r_dirty.passed);
    fs::remove_file(repo.join("untracked.tmp")).unwrap();

    // Script edit holds with review_before_exec_required until approved
    fs::write(repo.join("Makefile"), "test:\n\ttrue\n").unwrap();
    run_git(&repo, &["add", "."]);
    run_git(&repo, &["commit", "-m", "edit Makefile"]);
    let head2 = run_git(&repo, &["rev-parse", "HEAD"]);
    let r_hold = run_verify_gate(&RunVerifyGateOptions {
        worktree_path: &repo,
        base_ref: Some("main"),
        expected_head_sha: &head2,
        config: &cfg,
        pdd_bin: None,
        review_before_exec_approved: false,
        run_pdd_test: Some(false),
        run_pdd_prove: Some(false),
        timeout_ms: Some(15_000),
        env: &env,
        base_worktree_path: None,
        now_override_ms: Some(1_700_000_000_000),
    });
    assert!(!r_hold.passed);
    assert!(r_hold.review_before_exec_required);

    let r_approved = run_verify_gate(&RunVerifyGateOptions {
        worktree_path: &repo,
        base_ref: Some("main"),
        expected_head_sha: &head2,
        config: &cfg,
        pdd_bin: None,
        review_before_exec_approved: true,
        run_pdd_test: Some(false),
        run_pdd_prove: Some(false),
        timeout_ms: Some(15_000),
        env: &env,
        base_worktree_path: None,
        now_override_ms: Some(1_700_000_000_000),
    });
    assert!(r_approved.passed);
}

struct MergeMockGh {
    calls: RefCell<Vec<(String, String)>>,
    pull: Value,
}

impl GhClient for MergeMockGh {
    fn rest(&self, method: &str, path: &str, _body: Option<&Value>) -> Result<Value, GhApiError> {
        self.calls
            .borrow_mut()
            .push((method.to_string(), path.to_string()));
        if method == "GET" && path.ends_with("/pulls/77") {
            return Ok(self.pull.clone());
        }
        if method == "PUT" && path.ends_with("/pulls/77/merge") {
            return Ok(json!({ "merged": true, "sha": sha('a') }));
        }
        Ok(json!({}))
    }
}

#[test]
fn protected_paths_and_merge_gate_decisions() {
    // Immutable + custom + traversal fail-closed
    let p1 = match_protected_paths(&[".github/workflows/release.yml".into()], &[]);
    assert!(p1.protected);
    let p2 = match_protected_paths(&["infra/terraform/main.tf".into()], &["infra/**".into()]);
    assert!(p2.protected);
    let p3 = match_protected_paths(&["../escape.txt".into()], &[]);
    assert!(p3.protected);
    let p4 = match_protected_paths(&["src/feature.rs".into()], &["infra/**".into()]);
    assert!(!p4.protected);

    let head = sha('a');
    let pull = json!({
        "number": 77,
        "state": "open",
        "draft": false,
        "merged": false,
        "mergeable": true,
        "mergeable_state": "clean",
        "head": { "sha": head, "repo": { "full_name": "org/repo" } },
        "base": { "ref": "main", "repo": { "full_name": "org/repo" } },
        "node_id": "PR_77"
    });
    let receipts = GateReceipts {
        verify: VerifyReceipt {
            head_sha: Some(head.clone()),
            base_sha: Some(sha('1')),
            checked_at: "2026-01-01T00:00:00Z".into(),
            passed: true,
            review_before_exec_required: false,
            untrusted_script_edits: Vec::new(),
            checks: vec![VerifyCheckEntry {
                name: "git-status".into(),
                command: "git status".into(),
                exit_code: Some(0),
                duration_ms: 5,
                passed: true,
                summary: "ok".into(),
            }],
        },
        break_it: BreakItReceipt {
            head_sha: head.clone(),
            passed: true,
        },
        review: ReviewReceipt {
            head_sha: head.clone(),
            passed: true,
            verdict: Some("PASS".into()),
            must_fix: Vec::new(),
            advisory: vec![json!("minor style nit")],
            cross_family: true,
        },
    };
    let green_checks =
        vec![json!({ "name": "ci", "status": "completed", "conclusion": "success", "id": 10 })];
    let auto_cfg = make_config("auto", "true");
    let obs_cfg = make_config("observe", "true");
    let files = vec!["src/lib.rs".to_string()];

    // Observe mode always holds
    let d_obs = evaluate_merge_gate(&EvaluateMergeGateInput {
        pull: &pull,
        base_branch: "main",
        expected_repo: "org/repo",
        verified_head_sha: &head,
        changed_files: &files,
        config: &obs_cfg,
        receipts: Some(&receipts),
        checks: Some(&green_checks),
        unresolved_threads: Some(0),
        breaker_active: false,
        flake_reruns_used: Some(0),
        merge_queue_enabled: Some(false),
        allow_squash_merge: Some(true),
        allow_merge_commit: Some(true),
    });
    assert_eq!(d_obs.action, "held-observe");

    // Breaker active holds even in auto mode
    let d_brk = evaluate_merge_gate(&EvaluateMergeGateInput {
        pull: &pull,
        base_branch: "main",
        expected_repo: "org/repo",
        verified_head_sha: &head,
        changed_files: &files,
        config: &auto_cfg,
        receipts: Some(&receipts),
        checks: Some(&green_checks),
        unresolved_threads: Some(0),
        breaker_active: true,
        flake_reruns_used: Some(0),
        merge_queue_enabled: Some(false),
        allow_squash_merge: Some(true),
        allow_merge_commit: Some(true),
    });
    assert_eq!(d_brk.action, "held-breaker");

    // Protected path holds in auto mode
    let d_prot = evaluate_merge_gate(&EvaluateMergeGateInput {
        pull: &pull,
        base_branch: "main",
        expected_repo: "org/repo",
        verified_head_sha: &head,
        changed_files: &["WORKFLOW.md".into()],
        config: &auto_cfg,
        receipts: Some(&receipts),
        checks: Some(&green_checks),
        unresolved_threads: Some(0),
        breaker_active: false,
        flake_reruns_used: Some(0),
        merge_queue_enabled: Some(false),
        allow_squash_merge: Some(true),
        allow_merge_commit: Some(true),
    });
    assert_eq!(d_prot.action, "held-protected");
    assert!(!d_prot.matched_protected_paths.is_empty());

    // Cross-family review required in auto mode
    let mut same_fam = receipts.clone();
    same_fam.review.cross_family = false;
    let d_same = evaluate_merge_gate(&EvaluateMergeGateInput {
        pull: &pull,
        base_branch: "main",
        expected_repo: "org/repo",
        verified_head_sha: &head,
        changed_files: &files,
        config: &auto_cfg,
        receipts: Some(&same_fam),
        checks: Some(&green_checks),
        unresolved_threads: Some(0),
        breaker_active: false,
        flake_reruns_used: Some(0),
        merge_queue_enabled: Some(false),
        allow_squash_merge: Some(true),
        allow_merge_commit: Some(true),
    });
    assert_eq!(d_same.action, "blocked");

    // Auto mode with green checks + cross-family review merges via squash
    let gh = MergeMockGh {
        calls: RefCell::new(Vec::new()),
        pull: pull.clone(),
    };
    let exec_res = execute_merge_gate(
        &ExecuteMergeGateInput {
            owner: "org",
            repo: "repo",
            pr_number: 77,
            expected_head_sha: &head,
            base_branch: "main",
            config: &auto_cfg,
            receipts: Some(&receipts),
            changed_files: Some(&files),
            checks: Some(&green_checks),
            unresolved_threads: Some(0),
            breaker_active: false,
            flake_reruns_used: Some(0),
            merge_queue_enabled: Some(false),
            allow_squash_merge: Some(true),
            allow_merge_commit: Some(true),
        },
        &gh,
    );
    assert_eq!(exec_res.action, "merge-squash");
    assert!(exec_res.executed);
    assert!(gh
        .calls
        .borrow()
        .iter()
        .any(|(m, p)| m == "PUT" && p.ends_with("/pulls/77/merge")));
}

#[test]
fn post_merge_health_and_circuit_breaker_persistence() {
    let watched = vec![json!({
        "prNumber": 77,
        "mergeSha": sha('c'),
        "mergedAt": "2026-01-01T00:00:00Z",
        "closedIssues": [10, 11]
    })];

    // Base CI green -> red transition trips breaker
    let red_ci = vec![
        json!({
            "id": 1,
            "name": "ci",
            "head_sha": sha('b'),
            "status": "completed",
            "conclusion": "success",
            "created_at": "2025-12-31T23:55:00Z"
        }),
        json!({
            "id": 2,
            "name": "ci",
            "head_sha": sha('c'),
            "status": "completed",
            "conclusion": "failure",
            "created_at": "2026-01-01T00:05:00Z"
        }),
    ];
    let h1 = check_post_merge_health(&PostMergeHealthInput {
        watched_merges: &watched,
        base_ci_runs: &red_ci,
        recent_commits: &[],
        reopened_issues: &[],
        reopen_threshold: 2,
    })
    .expect("health 1");
    assert!(h1.tripped);
    assert_eq!(h1.trigger.as_deref(), Some("base-ci-red"));

    // Revert commit trips breaker
    let revert_commits = vec![json!({
        "sha": sha('d'),
        "message": format!("Revert \"Fix #10\"\n\nThis reverts commit {}.", sha('c')),
        "committed_at": "2026-01-01T00:10:00Z"
    })];
    let h2 = check_post_merge_health(&PostMergeHealthInput {
        watched_merges: &watched,
        base_ci_runs: &[],
        recent_commits: &revert_commits,
        reopened_issues: &[],
        reopen_threshold: 2,
    })
    .expect("health 2");
    assert!(h2.tripped);
    assert_eq!(h2.trigger.as_deref(), Some("revert-detected"));

    // Trip, read, corrupt fail-closed, and clear breaker state
    let tmp = TempDir::new().unwrap();
    let env = BTreeMap::new();
    let tripped = trip_circuit_breaker(
        Some(tmp.path()),
        "org/repo",
        Some("base-ci-red"),
        Some(&json!({ "pr": 77 })),
        Some(1_700_000_000_000),
        &env,
    )
    .expect("trip");
    assert!(tripped.active);
    assert_eq!(tripped.forced_mode.as_deref(), Some("observe"));
    assert!(!tripped.sticky_auto);

    let read1 = read_breaker_state(Some(tmp.path()), "org/repo", &env).expect("read");
    assert!(read1.active);
    assert_eq!(read1.reason.as_deref(), Some("base-ci-red"));

    // Corrupt breaker file fails closed (active: true)
    let state_path = tripped.state_path.expect("state path");
    fs::write(&state_path, "{corrupt json").unwrap();
    let corrupt = read_breaker_state(Some(tmp.path()), "org/repo", &env).expect("corrupt read");
    assert!(corrupt.active);

    // Clear resets active=false
    let cleared = clear_breaker_state(Some(tmp.path()), "org/repo", Some(1_700_000_005_000), &env)
        .expect("clear");
    assert!(!cleared.active);
}
