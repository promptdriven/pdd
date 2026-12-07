//! Ports of the JS Autopilot tests (`test/autopilot/*.test.mjs`) and the WORKFLOW.md
//! `metrics:` checks to the public `pdd_autopilot` API: verify-gate `external`/`perf` checks
//! with base trust, HEAD drift, `-z` paths, merge-gate decisions and lazy GitHub fetches,
//! post-merge health, breaker latch, WORKFLOW.md validation and default-branch detection,
//! claims, the stage runner, and tick outcomes.
#![allow(dead_code, unused_imports)]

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
    detect_build_script_edits, run_verify_gate, verify_receipt_matches_head, RunVerifyGateOptions,
    VerifyCheckEntry, VerifyReceipt,
};
use pdd_autopilot::workflow::{
    is_valid_branch_ref, load_playbook, load_workflow, parse_yaml_frontmatter,
    read_bundled_playbook, validate_workflow_config, WorkflowConfig, IMMUTABLE_PROTECTED_PATHS,
};
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use tempfile::TempDir;

// ---------------------------------------------------------------------------
// Shared helpers
// ---------------------------------------------------------------------------

fn git(dir: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .args(args)
        .current_dir(dir)
        .env("HOME", test_home())
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_AUTHOR_NAME", "Tester")
        .env("GIT_AUTHOR_EMAIL", "tester@example.com")
        .env("GIT_COMMITTER_NAME", "Tester")
        .env("GIT_COMMITTER_EMAIL", "tester@example.com")
        .output()
        .expect("git spawn");
    assert!(
        out.status.success(),
        "git {args:?} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn commit_all(dir: &Path, msg: &str) -> String {
    git(dir, &["add", "-A"]);
    git(dir, &["commit", "-q", "-m", msg]);
    git(dir, &["rev-parse", "HEAD"])
}

fn write(root: &Path, rel: &str, body: &str) {
    let p = root.join(rel);
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(p, body).unwrap();
}

/// A bare `origin` plus a clone-like repo on `branch` with `files`, pushed.
fn repo_with_origin(branch: &str, files: &[(&str, &str)]) -> (TempDir, PathBuf, PathBuf) {
    let tmp = TempDir::new().unwrap();
    let origin = tmp.path().join("origin.git");
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&origin).unwrap();
    fs::create_dir_all(&repo).unwrap();
    git(&origin, &["init", "-q", "--bare", "-b", branch]);
    git(&repo, &["init", "-q", "-b", branch]);
    git(
        &repo,
        &["remote", "add", "origin", origin.to_str().unwrap()],
    );
    for (rel, body) in files {
        write(&repo, rel, body);
    }
    commit_all(&repo, "init");
    git(&repo, &["push", "-q", "-u", "origin", branch]);
    (tmp, repo, origin)
}

fn base_env() -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    env.insert("PATH".into(), std::env::var("PATH").unwrap_or_default());
    env.insert("HOME".into(), test_home().to_string_lossy().into_owned());
    env.insert("GIT_CONFIG_GLOBAL".into(), "/dev/null".into());
    env.insert("GIT_CONFIG_NOSYSTEM".into(), "1".into());
    env
}

// One empty HOME for the whole test binary, so no test reads the real ~/.gitconfig or agent files.
fn test_home() -> &'static Path {
    static HOME: std::sync::OnceLock<TempDir> = std::sync::OnceLock::new();
    HOME.get_or_init(|| TempDir::new().unwrap()).path()
}

fn workflow_map() -> Map<String, Value> {
    parse_yaml_frontmatter(read_bundled_playbook("WORKFLOW.md").unwrap())
        .unwrap()
        .0
}

fn make_config(mode: &str, verify_cmd: &str, strategy: &str) -> WorkflowConfig {
    let mut fm = workflow_map();
    fm.insert("mode".into(), json!(mode));
    fm.insert("verify_command".into(), json!(verify_cmd));
    fm.insert("merge_strategy".into(), json!(strategy));
    validate_workflow_config(&fm).unwrap()
}

fn sha(ch: char) -> String {
    std::iter::repeat_n(ch, 40).collect()
}

fn worktree_count(repo: &Path) -> usize {
    git(repo, &["worktree", "list", "--porcelain"])
        .lines()
        .filter(|l| l.starts_with("worktree "))
        .count()
}

fn check<'a>(r: &'a VerifyReceipt, name: &str) -> Option<&'a VerifyCheckEntry> {
    r.checks.iter().find(|c| c.name == name)
}

fn gate(
    repo: &Path,
    head: &str,
    cfg: &WorkflowConfig,
    env: &BTreeMap<String, String>,
    approved: bool,
    base_wt: Option<&Path>,
) -> VerifyReceipt {
    run_verify_gate(&RunVerifyGateOptions {
        worktree_path: repo,
        base_ref: Some("main"),
        expected_head_sha: head,
        config: cfg,
        pdd_bin: None,
        review_before_exec_approved: approved,
        run_pdd_test: Some(false),
        run_pdd_prove: Some(false),
        timeout_ms: Some(20_000),
        env,
        base_worktree_path: base_wt,
        now_override_ms: Some(1_700_000_000_000),
    })
}

// ---------------------------------------------------------------------------
// gates-and-breaker.test.mjs: verify gate
// ---------------------------------------------------------------------------

/// PR B: `verify.external` and `verify.perf` come from the trusted base `pdd.json`, run
/// only for matching paths and host capabilities, compare base vs head samples in a temp
/// worktree that is removed again, and never see GH_TOKEN.
#[test]
fn verify_gate_external_and_perf_checks_use_base_trusted_pdd_json() {
    let pdd_json = json!({"verify": {
        "external": [
            {"id": "cli-e2e", "kind": "cli", "run": "sh scripts/cli.sh"},
            {"id": "web", "kind": "playwright", "when": ["ui/**"], "run": "sh scripts/web.sh", "needs": ["browser"]},
            {"id": "env-probe", "kind": "cli", "when": ["probe/**"], "run": "sh scripts/probe.sh"},
            {"id": "inject", "kind": "cli", "when": ["inject/**"], "run": "sh scripts/cli.sh; rm -rf /"}
        ],
        "perf": [{"id": "render-budget", "when": ["src/**"], "run": "sh scripts/bench.sh",
                  "metric": "json:render_ms", "max_regression_pct": 20, "min_delta_ms": 10, "samples": 3}]
    }});
    let (_tmp, repo, _origin) = repo_with_origin(
        "main",
        &[
            ("pdd.json", &pdd_json.to_string()),
            ("src/value.txt", "100"),
            ("ui/view.txt", "v1"),
            ("scripts/cli.sh", "echo cli-ok\n"),
            ("scripts/web.sh", "echo web-ok\n"),
            ("scripts/probe.sh", "[ -z \"$GH_TOKEN\" ] || exit 9\necho clean\n"),
            (
                "scripts/bench.sh",
                "v=$(cat src/value.txt)\n[ \"$v\" = crash ] && exit 7\necho \"{\\\"render_ms\\\": $v}\"\n",
            ),
        ],
    );
    let cfg = make_config("observe", "", "squash");
    let env = base_env();
    git(&repo, &["checkout", "-q", "-b", "feat"]);

    // Small change: external runs, the unmatched one does not, perf passes.
    write(&repo, "src/value.txt", "105");
    let head = commit_all(&repo, "small");
    let r = gate(&repo, &head, &cfg, &env, false, None);
    assert!(r.passed, "{:?}", r.checks);
    assert!(check(&r, "external:cli-e2e").unwrap().passed);
    assert!(check(&r, "external:web").is_none());
    let perf = check(&r, "perf:render-budget").unwrap();
    assert!(
        perf.passed && perf.summary.contains("base=100 head=105"),
        "{perf:?}"
    );
    assert_eq!(worktree_count(&repo), 1, "base worktree must be removed");

    // Big regression fails.
    write(&repo, "src/value.txt", "165");
    let head = commit_all(&repo, "slow");
    let r = gate(&repo, &head, &cfg, &env, false, None);
    let perf = check(&r, "perf:render-budget").unwrap();
    assert!(!r.passed && !perf.passed, "{perf:?}");
    assert!(perf.summary.contains("REGRESSION") && perf.summary.contains("head=165"));
    assert_eq!(worktree_count(&repo), 1);

    // A head-side pdd.json cannot loosen the budget: the base config still applies, and
    // without approval the edit holds before any external or perf command runs.
    let mut weak = pdd_json.clone();
    weak["verify"]["perf"][0]["max_regression_pct"] = json!(500);
    write(&repo, "pdd.json", &weak.to_string());
    let head = commit_all(&repo, "weaken budget");
    let r = gate(&repo, &head, &cfg, &env, true, None);
    let perf = check(&r, "perf:render-budget").unwrap();
    assert!(!r.passed && perf.summary.contains("REGRESSION"), "{perf:?}");
    let held = gate(&repo, &head, &cfg, &env, false, None);
    assert!(held.review_before_exec_required);
    assert!(held
        .untrusted_script_edits
        .contains(&"pdd.json".to_string()));
    assert!(!held
        .checks
        .iter()
        .any(|c| c.name.starts_with("external:") || c.name.starts_with("perf:")));

    // Missing capability, bad base worktree, failing head sample, GH_TOKEN, shell syntax.
    git(&repo, &["checkout", "-q", "-b", "caps", "origin/main"]);
    write(&repo, "ui/view.txt", "v2");
    write(&repo, "probe/x.txt", "x");
    write(&repo, "inject/x.txt", "x");
    let head = commit_all(&repo, "ui");
    let mut caps_env = env.clone();
    caps_env.insert("PDD_CAPABILITIES".into(), "!browser".into());
    caps_env.insert("GH_TOKEN".into(), format!("ghp_{}", "A".repeat(36)));
    let r = gate(&repo, &head, &cfg, &caps_env, false, None);
    let web = check(&r, "external:web").unwrap();
    assert!(!web.passed && web.summary.contains("missing host capability: browser"));
    assert!(
        check(&r, "external:env-probe").unwrap().passed,
        "{:?}",
        r.checks
    );
    let inject = check(&r, "external:inject").unwrap();
    assert!(!inject.passed && inject.summary.contains("shell metacharacter"));

    git(&repo, &["checkout", "-q", "-b", "crash", "origin/main"]);
    write(&repo, "src/value.txt", "crash");
    let head = commit_all(&repo, "crash");
    let r = gate(&repo, &head, &cfg, &env, false, None);
    let perf = check(&r, "perf:render-budget").unwrap();
    assert_eq!(perf.exit_code, Some(7));
    assert!(perf.summary.contains("head sample 1"), "{perf:?}");
    let r = gate(
        &repo,
        &head,
        &cfg,
        &env,
        false,
        Some(Path::new("/nonexistent/x")),
    );
    let perf = check(&r, "perf:render-budget").unwrap();
    assert!(!perf.passed && perf.summary.contains("invalid baseWorktreePath"));
    assert_eq!(worktree_count(&repo), 1);
}

/// V4/V8/Wave R2: a bad SHA, HEAD drift during the run, a symlinked `.git` and a dirty
/// tracked file fail closed; failure summaries are redacted and capped.
#[test]
fn verify_gate_head_drift_bad_sha_git_symlink_and_redacted_failures() {
    let (_tmp, repo, _origin) = repo_with_origin("main", &[("app.txt", "v1\n")]);
    git(&repo, &["checkout", "-q", "-b", "pdd/issue-5"]);
    write(&repo, "app.txt", "v2\n");
    write(&repo, "second.txt", "s\n");
    let head = commit_all(&repo, "fix");
    let env = base_env();
    let ok_cfg = make_config("observe", "true", "squash");

    let r = gate(&repo, "abc1234", &ok_cfg, &env, false, None);
    assert!(!r.passed);
    assert_eq!(r.checks[0].name, "preflight-sha");

    let drift = make_config("observe", "git checkout --quiet --detach HEAD~1", "squash");
    let r = gate(&repo, &head, &drift, &env, false, None);
    let last = r.checks.last().unwrap();
    assert!(!r.passed);
    assert_eq!(last.name, "git-head-post");
    assert!(last.summary.contains("HEAD SHA drifted"), "{last:?}");
    assert_eq!(r.head_sha.as_deref(), Some(head.as_str()));
    git(&repo, &["checkout", "-q", "pdd/issue-5"]);

    let tok = format!("ghp_{}", "Z9".repeat(18));
    let leak = make_config("observe", &format!("git {tok}"), "squash");
    let r = gate(&repo, &head, &leak, &env, false, None);
    let tests = check(&r, "repo-tests").unwrap();
    assert!(!tests.passed && tests.exit_code != Some(0));
    assert!(!tests.summary.contains(&tok) && !tests.command.contains(&tok));
    let noisy = make_config("observe", "git log --bogus-flag-xyz", "squash");
    let r = gate(&repo, &head, &noisy, &env, false, None);
    let tests = check(&r, "repo-tests").unwrap();
    assert!(tests.summary.lines().count() <= 12 && tests.summary.len() <= 1500);

    write(&repo, "app.txt", "dirty\n");
    let r = gate(&repo, &head, &ok_cfg, &env, false, None);
    assert!(!r.passed);
    assert!(check(&r, "git-status")
        .unwrap()
        .summary
        .contains("Working tree is dirty"));
    git(&repo, &["checkout", "--", "app.txt"]);

    fs::rename(repo.join(".git"), repo.join("realgit")).unwrap();
    symlink(repo.join("realgit"), repo.join(".git")).unwrap();
    let r = gate(&repo, &head, &ok_cfg, &env, false, None);
    assert!(!r.passed);
    assert_eq!(r.checks[0].name, "preflight-worktree");
    assert!(r.checks[0].summary.contains("must not be a symlink"));
}

/// Tier 4 C-01: changed paths come from `git diff -z`, so UTF-8 names are matched as
/// written even with `core.quotepath=true`.
#[test]
fn verify_gate_reads_utf8_and_backslash_paths_via_git_z() {
    let (_tmp, repo, _origin) = repo_with_origin("main", &[("app.txt", "v1\n")]);
    git(&repo, &["config", "core.quotepath", "true"]);
    let env = base_env();
    let cfg = make_config("observe", "true", "squash");
    for (i, (rel, held)) in [
        ("src/caf\u{e9}.rs", false),
        (".github/workflows/ci-\u{e9}.yml", true),
    ]
    .into_iter()
    .enumerate()
    {
        git(
            &repo,
            &["checkout", "-q", "-b", &format!("b{i}"), "origin/main"],
        );
        write(&repo, rel, "x\n");
        let head = commit_all(&repo, rel);
        let r = gate(&repo, &head, &cfg, &env, false, None);
        assert_eq!(r.review_before_exec_required, held, "{rel}: {:?}", r.checks);
        if held {
            assert_eq!(r.untrusted_script_edits, vec![rel.to_string()], "{rel}");
        } else {
            assert!(r.passed && r.untrusted_script_edits.is_empty(), "{rel}");
        }
    }
}

/// M1/L4 R3/V1/V9: protected-path and script-edit matching, CODEOWNERS (no exec hold but
/// still a merge hold), invalid paths and patterns, and receipt-vs-HEAD reasons.
#[test]
fn protected_paths_script_edits_and_receipt_reasons() {
    let s = |v: &[&str]| v.iter().map(|x| (*x).to_string()).collect::<Vec<_>>();
    let owners = match_protected_paths(&s(&[".github/CODEOWNERS", "CODEOWNERS"]), &[]);
    assert!(owners.protected);
    assert_eq!(owners.matched, s(&[".github/CODEOWNERS", "CODEOWNERS"]));
    assert!(
        !detect_build_script_edits(&s(&[".github/CODEOWNERS", "CODEOWNERS"]))
            .has_untrusted_script_edits
    );
    for (files, custom, protected) in [
        (&[".GITHUB/Workflows/ci.yml"][..], &[][..], true),
        (&["MAKEFILE"], &[], true),
        (&["./pdd.json"], &[], true),
        (&["src\\..\\package.json"], &[], true),
        (&["config/prod/caf\u{e9}.json"], &["config/prod/**"], true),
        (&["src/caf\u{e9}.rs"], &["config/prod/**"], false),
    ] {
        assert_eq!(
            match_protected_paths(&s(files), &s(custom)).protected,
            protected,
            "{files:?}"
        );
    }
    for bad in [
        "\".github/workflows/ci-\\303\\251.yml\"",
        "config/prod\n.json",
        "   ",
    ] {
        let r = match_protected_paths(&s(&[bad]), &[]);
        assert!(r.protected, "{bad:?}");
        assert_eq!(r.matched, s(&["<invalid-path>"]), "{bad:?}");
    }
    assert_eq!(
        match_protected_paths(&s(&["src/a.rs"]), &s(&["a/[b"])).matched,
        s(&["<invalid-protected-pattern>"])
    );

    let scripts = detect_build_script_edits(&s(&[
        ".github/workflows/ci.yml",
        "package.json",
        "WORKFLOW.md",
        "pdd.json",
    ]));
    assert_eq!(scripts.matched_files.len(), 4);
    for (file, held) in [
        ("packages/a/tools/x.js", true),
        ("test/helpers/h.js", true),
        (".husky/pre-commit", true),
        ("../x", true),
        ("/abs", true),
        ("src\\app.mjs", false),
        ("src/devtools/build.mjs", false),
    ] {
        assert_eq!(
            detect_build_script_edits(&s(&[file])).has_untrusted_script_edits,
            held,
            "{file}"
        );
    }

    let head = sha('a');
    let good = VerifyReceipt {
        head_sha: Some(head.clone()),
        base_sha: Some(sha('1')),
        checked_at: "2026-01-01T00:00:00Z".into(),
        passed: true,
        review_before_exec_required: false,
        untrusted_script_edits: Vec::new(),
        checks: vec![VerifyCheckEntry {
            name: "repo-tests".into(),
            command: "true".into(),
            exit_code: Some(0),
            duration_ms: 1,
            passed: true,
            summary: "ok".into(),
        }],
    };
    assert!(verify_receipt_matches_head(&good, &head).is_ok());
    assert_eq!(
        verify_receipt_matches_head(&good, "nope"),
        Err("invalid-head-sha")
    );
    type Change = Box<dyn Fn(&mut VerifyReceipt)>;
    let cases: Vec<(Change, &str)> = vec![
        (
            Box::new(|r| r.review_before_exec_required = true),
            "review-before-exec-required",
        ),
        (Box::new(|r| r.passed = false), "receipt-not-passed"),
        (
            Box::new(|r| r.head_sha = Some(sha('b'))),
            "head-sha-mismatch",
        ),
        (
            Box::new(|r| r.checks[0].exit_code = Some(1)),
            "invalid-or-failed-checks",
        ),
        (
            Box::new(|r| r.base_sha = Some("xyz".into())),
            "invalid-receipt-base-sha",
        ),
        (
            Box::new(|r| r.checked_at = "nope".into()),
            "invalid-checked-at",
        ),
    ];
    for (change, reason) in cases {
        let mut r = good.clone();
        change(&mut r);
        assert_eq!(verify_receipt_matches_head(&r, &head), Err(reason));
    }
}

// ---------------------------------------------------------------------------
// gates-and-breaker.test.mjs: merge gate
// ---------------------------------------------------------------------------

fn pull_json(head: &str) -> Value {
    json!({
        "number": 77, "state": "open", "draft": false, "merged": false, "merged_at": null,
        "mergeable": true, "mergeable_state": "clean",
        "head": { "sha": head, "ref": "pdd/issue-7", "repo": { "full_name": "acme/demo" } },
        "base": { "ref": "main", "repo": { "full_name": "acme/demo" } },
        "node_id": "PR_77"
    })
}

fn receipts(head: &str) -> GateReceipts {
    GateReceipts {
        verify: VerifyReceipt {
            head_sha: Some(head.to_string()),
            base_sha: Some(sha('1')),
            checked_at: "2026-01-01T00:00:00Z".into(),
            passed: true,
            review_before_exec_required: false,
            untrusted_script_edits: Vec::new(),
            checks: vec![VerifyCheckEntry {
                name: "git-status".into(),
                command: "git status".into(),
                exit_code: Some(0),
                duration_ms: 1,
                passed: true,
                summary: "ok".into(),
            }],
        },
        break_it: BreakItReceipt {
            head_sha: head.to_string(),
            passed: true,
        },
        review: ReviewReceipt {
            head_sha: head.to_string(),
            passed: true,
            verdict: Some("PASS".into()),
            must_fix: Vec::new(),
            advisory: Vec::new(),
            cross_family: true,
        },
    }
}

struct GateCase {
    pull: Value,
    receipts: Option<GateReceipts>,
    files: Vec<String>,
    checks: Vec<Value>,
    threads: Option<usize>,
    reruns: Option<i64>,
    mq: Option<bool>,
    sq: Option<bool>,
    mc: Option<bool>,
    verified: String,
}

impl GateCase {
    fn new() -> Self {
        let head = sha('a');
        Self {
            pull: pull_json(&head),
            receipts: Some(receipts(&head)),
            files: vec!["src/lib.rs".into()],
            checks: vec![json!({"name": "ci", "status": "completed", "conclusion": "success"})],
            threads: Some(0),
            reruns: Some(0),
            mq: Some(false),
            sq: Some(true),
            mc: Some(true),
            verified: head,
        }
    }

    fn decide(&self, cfg: &WorkflowConfig) -> (String, String) {
        let d = evaluate_merge_gate(&EvaluateMergeGateInput {
            pull: &self.pull,
            base_branch: "main",
            expected_repo: "acme/demo",
            verified_head_sha: &self.verified,
            changed_files: &self.files,
            config: cfg,
            receipts: self.receipts.as_ref(),
            checks: Some(&self.checks),
            unresolved_threads: self.threads,
            breaker_active: false,
            flake_reruns_used: self.reruns,
            merge_queue_enabled: self.mq,
            allow_squash_merge: self.sq,
            allow_merge_commit: self.mc,
        });
        (d.action, d.reason)
    }
}

/// M2/Tier 2: PR identity and receipt problems block with a named reason.
#[test]
fn merge_gate_blocks_on_pr_identity_and_receipt_problems() {
    let auto = make_config("auto", "true", "squash");
    type Change = Box<dyn Fn(&mut GateCase)>;
    let rows: Vec<(Change, &str)> = vec![
        (
            Box::new(|c| c.pull["state"] = json!("closed")),
            "pr-not-open",
        ),
        (
            Box::new(|c| c.pull["merged_at"] = json!("2026-01-01T00:00:00Z")),
            "pr-not-open",
        ),
        (Box::new(|c| c.pull["draft"] = json!(true)), "pr-is-draft"),
        (
            Box::new(|c| c.pull["base"]["ref"] = json!("dev")),
            "base-branch-mismatch",
        ),
        (
            Box::new(|c| c.pull["base"]["repo"]["full_name"] = json!("evil/demo")),
            "base-repo-mismatch",
        ),
        (
            Box::new(|c| c.pull["head"]["sha"] = json!(sha('b'))),
            "head-sha-mismatch",
        ),
        (
            Box::new(|c| c.pull["mergeable_state"] = json!("dirty")),
            "pr-merge-conflict",
        ),
        (
            Box::new(|c| c.verified = "abc".into()),
            "invalid-verified-head-sha",
        ),
        (Box::new(|c| c.receipts = None), "missing-receipts"),
        (
            Box::new(|c| c.receipts.as_mut().unwrap().break_it.passed = false),
            "break-it-not-passed",
        ),
        (
            Box::new(|c| c.receipts.as_mut().unwrap().break_it.head_sha = sha('b')),
            "break-it-sha-mismatch",
        ),
        (
            Box::new(|c| c.receipts.as_mut().unwrap().review.verdict = Some("FAIL".into())),
            "review-not-passed",
        ),
        (
            Box::new(|c| c.receipts.as_mut().unwrap().review.must_fix = vec![json!("x")]),
            "review-has-must-fix",
        ),
        (
            Box::new(|c| c.receipts.as_mut().unwrap().review.advisory = vec![json!("n"); 8]),
            "review-exceeds-findings-cap",
        ),
        (
            Box::new(|c| c.receipts.as_mut().unwrap().review.cross_family = false),
            "cross-family-review-required",
        ),
        (
            Box::new(|c| c.receipts.as_mut().unwrap().verify.passed = false),
            "receipt-not-passed",
        ),
        (Box::new(|c| c.threads = None), "unknown-unresolved-threads"),
        (
            Box::new(|c| c.threads = Some(1)),
            "unresolved-review-threads",
        ),
    ];
    for (change, reason) in rows {
        let mut c = GateCase::new();
        change(&mut c);
        assert_eq!(c.decide(&auto), ("blocked".into(), reason.into()));
    }
    let mut c = GateCase::new();
    c.receipts.as_mut().unwrap().review.advisory = vec![json!("n"); 7];
    assert_eq!(c.decide(&auto).0, "merge-squash");
    c.files = vec![".github/CODEOWNERS".into()];
    assert_eq!(c.decide(&auto).0, "held-protected");
}

/// M3/M8/Tier 3: CI check formats, flake rerun caps and allowed merge methods.
#[test]
fn merge_gate_ci_formats_flake_caps_and_merge_methods() {
    let ok = json!({"name": "ci", "status": "completed", "conclusion": "success"});
    let flaky = json!({"name": "t", "status": "completed", "conclusion": "failure",
                       "details_url": "https://github.com/acme/demo/actions/runs/500/job/901"});
    let squash = make_config("auto", "true", "squash");
    type Row<'a> = (Vec<Value>, Option<i64>, (&'a str, &'a str));
    let rows: Vec<Row> = vec![
        (vec![], Some(0), ("blocked", "no-ci-checks")),
        (
            vec![json!({"name": "ci", "status": "in_progress", "conclusion": null})],
            Some(0),
            ("blocked", "ci-checks-pending"),
        ),
        (
            vec![json!({"state": "pending"})],
            Some(0),
            ("blocked", "ci-checks-pending"),
        ),
        (
            vec![json!({"status": "completed", "conclusion": "action_required", "jobId": 9})],
            Some(0),
            ("blocked", "ci-checks-failed"),
        ),
        (
            vec![json!({"status": "completed", "conclusion": "cancelled", "id": 5})],
            Some(0),
            ("blocked", "ci-checks-failed"),
        ),
        (
            vec![ok.clone(), flaky.clone()],
            Some(0),
            ("rerun-flake", "retry-failed-ci-shard"),
        ),
        (
            vec![ok.clone(), flaky.clone()],
            Some(1),
            ("blocked", "flake-rerun-exhausted"),
        ),
        (
            vec![{
                let mut f = flaky.clone();
                f["rerunCount"] = json!(1);
                f
            }],
            Some(0),
            ("blocked", "flake-rerun-exhausted"),
        ),
        (
            vec![{
                let mut f = flaky.clone();
                f["run_attempt"] = json!(2);
                f
            }],
            Some(0),
            ("blocked", "flake-rerun-exhausted"),
        ),
        (
            vec![{
                let mut f = flaky.clone();
                f["rerunCount"] = json!(-1);
                f
            }],
            Some(0),
            ("blocked", "invalid-flake-rerun-count"),
        ),
        (
            vec![json!("not-an-object")],
            Some(0),
            ("blocked", "invalid-check-entry"),
        ),
        (
            vec![
                json!({"name": "unit", "passed": true}),
                json!({"state": "success"}),
            ],
            Some(0),
            ("merge-squash", "ready-for-squash-merge"),
        ),
    ];
    for (checks, reruns, want) in rows {
        let mut c = GateCase::new();
        c.checks = checks.clone();
        c.reruns = reruns;
        assert_eq!(
            c.decide(&squash),
            (want.0.into(), want.1.into()),
            "{checks:?}"
        );
    }

    for (strategy, mq, sq, mc, action) in [
        ("merge-queue", true, true, true, "enqueue-mq"),
        ("merge-queue", false, true, true, "merge-squash"),
        ("merge-queue", false, false, true, "merge-commit"),
        ("merge-queue", false, false, false, "blocked"),
        ("squash", false, false, true, "blocked"),
        ("merge", false, true, true, "merge-commit"),
        ("merge", false, true, false, "merge-squash"),
        ("merge", false, false, false, "blocked"),
    ] {
        let mut c = GateCase::new();
        (c.mq, c.sq, c.mc) = (Some(mq), Some(sq), Some(mc));
        let cfg = make_config("auto", "true", strategy);
        assert_eq!(
            c.decide(&cfg).0,
            action,
            "{strategy} mq={mq} sq={sq} mc={mc}"
        );
    }
}

struct RecordingGh {
    pull: Value,
    files: Value,
    check_runs: Value,
    meta: Value,
    enqueue: Value,
    pull_error: Option<String>,
    calls: Mutex<Vec<(String, String, Value)>>,
    gql: Mutex<Vec<Value>>,
}

impl RecordingGh {
    fn new(pull: Value) -> Self {
        Self {
            pull,
            files: json!([{"filename": "src/app.rs"}]),
            check_runs: json!({"check_runs": [{"name": "ci", "status": "completed", "conclusion": "success"}]}),
            meta: json!({"data": {"repository": {"squashMergeAllowed": true, "mergeCommitAllowed": true, "mergeQueue": null,
                "pullRequest": {"id": "PR_FETCHED_77", "reviewThreads": {"nodes": [{"isResolved": true}], "pageInfo": {"hasNextPage": false}}}}}}),
            enqueue: json!({"data": {"enqueuePullRequest": {"mergeQueueEntry": {"id": "MQE_77"}}}}),
            pull_error: None,
            calls: Mutex::new(Vec::new()),
            gql: Mutex::new(Vec::new()),
        }
    }

    fn mutations(&self) -> Vec<(String, String, Value)> {
        let calls = self.calls.lock().unwrap();
        calls.iter().filter(|c| c.0 != "GET").cloned().collect()
    }
}

impl GhClient for RecordingGh {
    fn rest(&self, method: &str, path: &str, body: Option<&Value>) -> Result<Value, GhApiError> {
        self.calls.lock().unwrap().push((
            method.into(),
            path.into(),
            body.cloned().unwrap_or(Value::Null),
        ));
        match (method, path) {
            ("GET", "repos/acme/demo/pulls/77") => match &self.pull_error {
                Some(msg) => Err(GhApiError::new(msg.clone(), Some(500), "x")),
                None => Ok(self.pull.clone()),
            },
            ("GET", "repos/acme/demo/pulls/77/files?per_page=100") => Ok(self.files.clone()),
            ("GET", p) if p.ends_with("/check-runs?per_page=100") => Ok(self.check_runs.clone()),
            ("PUT", "repos/acme/demo/pulls/77/merge") => {
                Ok(json!({"merged": true, "sha": sha('e')}))
            }
            _ => Ok(json!({})),
        }
    }

    fn graphql(&self, query: &str, variables: &Value) -> Result<Value, GhApiError> {
        self.gql
            .lock()
            .unwrap()
            .push(json!({"query": query, "variables": variables}));
        Ok(if query.contains("enqueuePullRequest") {
            self.enqueue.clone()
        } else {
            self.meta.clone()
        })
    }
}

fn exec_lazy(
    gh: &RecordingGh,
    cfg: &WorkflowConfig,
    checks: Option<&[Value]>,
) -> (String, String, bool) {
    let head = sha('a');
    let rc = receipts(&head);
    let r = execute_merge_gate(
        &ExecuteMergeGateInput {
            owner: "acme",
            repo: "demo",
            pr_number: 77,
            expected_head_sha: &head,
            base_branch: "main",
            config: cfg,
            receipts: Some(&rc),
            changed_files: None,
            checks,
            unresolved_threads: None,
            breaker_active: false,
            flake_reruns_used: None,
            merge_queue_enabled: None,
            allow_squash_merge: None,
            allow_merge_commit: None,
        },
        gh,
    );
    (r.action, r.reason, r.executed)
}

/// M4–M7: the merge gate fetches PR files, check runs and GraphQL metadata only when the
/// caller did not pass them, fails closed on truncated or malformed thread data, holds
/// renamed protected files, picks rerun endpoints and redacts errors.
#[test]
fn execute_merge_gate_lazy_fetches_and_fail_closed_metadata() {
    let auto_mq = make_config("auto", "true", "merge-queue");
    let mut no_node = pull_json(&sha('a'));
    no_node.as_object_mut().unwrap().remove("node_id");

    // Merge queue on the repo: lazy files + checks + meta, enqueue with the fetched PR id.
    let mut gh = RecordingGh::new(no_node.clone());
    gh.meta["data"]["repository"]["mergeQueue"] = json!({"id": "MQ_1"});
    assert_eq!(
        exec_lazy(&gh, &auto_mq, None),
        ("enqueue-mq".into(), "ready-for-merge-queue".into(), true)
    );
    let gql = gh.gql.lock().unwrap().clone();
    assert_eq!(gql.len(), 2);
    assert_eq!(
        gql[1]["variables"],
        json!({"pullRequestId": "PR_FETCHED_77", "expectedHeadOid": sha('a')})
    );
    assert!(gh
        .calls
        .lock()
        .unwrap()
        .iter()
        .any(|c| c.1 == "repos/acme/demo/pulls/77/files?per_page=100"));

    // Merge queue only on the PR node.
    let mut gh = RecordingGh::new(no_node.clone());
    gh.meta["data"]["repository"]["pullRequest"]["mergeQueue"] = json!({"id": "x"});
    assert_eq!(exec_lazy(&gh, &auto_mq, None).0, "enqueue-mq");

    // Merge flags from GraphQL: no queue, squash off -> merge commit PUT.
    let mut gh = RecordingGh::new(no_node.clone());
    gh.meta["data"]["repository"]["squashMergeAllowed"] = json!(false);
    assert_eq!(exec_lazy(&gh, &auto_mq, None).0, "merge-commit");
    let puts = gh.mutations();
    assert_eq!(puts.len(), 1);
    assert_eq!(puts[0].2, json!({"sha": sha('a'), "merge_method": "merge"}));

    // Thread metadata fails closed with no mutation.
    for (page_info, reason) in [
        (json!({"hasNextPage": true}), "review-threads-truncated"),
        (json!({"hasNextPage": "false"}), "invalid-pr-meta"),
        (Value::Null, "invalid-pr-meta"),
    ] {
        let mut gh = RecordingGh::new(no_node.clone());
        gh.meta["data"]["repository"]["pullRequest"]["reviewThreads"]["pageInfo"] = page_info;
        let (action, got, executed) = exec_lazy(&gh, &auto_mq, None);
        assert_eq!(
            (action.as_str(), got.as_str(), executed),
            ("blocked", reason, false)
        );
        assert!(gh.mutations().is_empty());
    }

    // A rename away from a protected path is still held.
    let mut gh = RecordingGh::new(no_node.clone());
    gh.files =
        json!([{"filename": "src/new.yml", "previous_filename": ".github/workflows/ci.yml"}]);
    assert_eq!(exec_lazy(&gh, &auto_mq, None).0, "held-protected");
    assert!(gh.mutations().is_empty() && gh.gql.lock().unwrap().len() == 1);

    // Head moved since verification.
    let mut moved = no_node.clone();
    moved["head"]["sha"] = json!(sha('b'));
    let gh = RecordingGh::new(moved);
    assert_eq!(
        exec_lazy(&gh, &auto_mq, None),
        ("blocked".into(), "head-sha-mismatch".into(), false)
    );

    // Flake reruns use the job endpoint when a job id is known, else the run endpoint.
    let squash = make_config("auto", "true", "squash");
    let gh = RecordingGh::new(no_node.clone());
    let checks = vec![
        json!({"name": "a", "status": "completed", "conclusion": "failure", "details_url": "https://github.com/acme/demo/actions/runs/500/job/901"}),
        json!({"name": "b", "status": "completed", "conclusion": "failure", "details_url": "https://github.com/acme/demo/actions/runs/600"}),
    ];
    assert_eq!(exec_lazy(&gh, &squash, Some(&checks)).0, "rerun-flake");
    let posts: Vec<String> = gh.mutations().into_iter().map(|c| c.1).collect();
    assert_eq!(
        posts,
        [
            "repos/acme/demo/actions/jobs/901/rerun",
            "repos/acme/demo/actions/runs/600/rerun-failed-jobs"
        ]
    );

    // Errors are redacted; an enqueue reply without an entry id fails closed.
    let tok = format!("ghp_{}", "Q".repeat(36));
    let mut gh = RecordingGh::new(no_node.clone());
    gh.pull_error = Some(format!("boom token={tok}"));
    let (_, reason, _) = exec_lazy(&gh, &auto_mq, None);
    assert!(
        reason.starts_with("pull-fetch-failed") && !reason.contains(&tok),
        "{reason}"
    );
    let mut gh = RecordingGh::new(no_node);
    gh.meta["data"]["repository"]["mergeQueue"] = json!({"id": "MQ_1"});
    gh.enqueue = json!({"data": {"enqueuePullRequest": {"mergeQueueEntry": {}}}});
    assert_eq!(
        exec_lazy(&gh, &auto_mq, None).1,
        "enqueue-mq-invalid-response"
    );

    // Observe mode never fetches GraphQL when threads are known.
    let observe = make_config("observe", "true", "squash");
    let gh = RecordingGh::new(pull_json(&sha('a')));
    let head = sha('a');
    let rc = receipts(&head);
    let files = vec!["src/a.rs".to_string()];
    let r = execute_merge_gate(
        &ExecuteMergeGateInput {
            owner: "acme",
            repo: "demo",
            pr_number: 77,
            expected_head_sha: &head,
            base_branch: "main",
            config: &observe,
            receipts: Some(&rc),
            changed_files: Some(&files),
            checks: None,
            unresolved_threads: Some(0),
            breaker_active: false,
            flake_reruns_used: Some(0),
            merge_queue_enabled: Some(false),
            allow_squash_merge: Some(true),
            allow_merge_commit: Some(true),
        },
        &gh,
    );
    assert_eq!(r.action, "held-observe");
    assert!(gh.gql.lock().unwrap().is_empty());
    assert_eq!(gh.calls.lock().unwrap().len(), 1);
}

// ---------------------------------------------------------------------------
// gates-and-breaker.test.mjs: post-merge health and breaker state
// ---------------------------------------------------------------------------

fn run(name: &str, head: &str, conclusion: &str, at: &str) -> Value {
    json!({"name": name, "head_sha": head, "status": "completed", "conclusion": conclusion, "created_at": at})
}

/// B1–B6/Tier 5: base CI turns red only after a green run, per workflow; revert detection
/// by structured fields, trailer or GitHub header; reopened-issue threshold with filters.
#[test]
fn post_merge_health_matrix() {
    let watched = vec![
        json!({"prNumber": 77, "mergeSha": sha('c'), "mergedAt": "2026-01-01T00:00:00Z", "closedIssues": [10, 11]}),
    ];
    let health = |runs: &[Value], commits: &[Value], reopened: &[Value], w: &[Value]| {
        check_post_merge_health(&PostMergeHealthInput {
            watched_merges: w,
            base_ci_runs: runs,
            recent_commits: commits,
            reopened_issues: reopened,
            reopen_threshold: 2,
        })
        .unwrap()
    };
    let t = |h: u32, m: u32| format!("2026-01-01T{h:02}:{m:02}:00Z");
    let before = "2025-12-31T23:00:00Z";
    let none: &[Value] = &[];

    // No earlier green, recovered, red on another sha before the merge: no trip.
    for runs in [
        vec![
            run("ci", &sha('b'), "failure", before),
            run("ci", &sha('c'), "failure", &t(0, 5)),
        ],
        vec![
            run("ci", &sha('b'), "success", before),
            run("ci", &sha('c'), "failure", &t(0, 5)),
            run("ci", &sha('d'), "success", &t(0, 9)),
        ],
        vec![
            run("ci", &sha('b'), "success", before),
            run("ci", &sha('e'), "failure", "2025-12-31T23:30:00Z"),
        ],
    ] {
        assert!(!health(&runs, none, none, &watched).tripped, "{runs:?}");
    }
    let lint = vec![
        run("ci", &sha('b'), "success", before),
        run("lint", &sha('b'), "success", before),
        run("lint", &sha('c'), "failure", &t(0, 5)),
        json!({"name": "ci", "head_sha": sha('c'), "status": "in_progress", "created_at": t(0, 6)}),
    ];
    let h = health(&lint, none, none, &watched);
    assert_eq!(h.trigger.as_deref(), Some("base-ci-red"));
    assert_eq!(h.evidence.unwrap()["workflow"], "lint");
    let aliased =
        vec![json!({"pr": 77, "merge_commit_sha": sha('c'), "merged_at": "2026-01-01T00:00:00Z"})];
    let runs = vec![
        json!({"workflowName": "ci", "headSha": sha('b'), "conclusion": "success", "createdAt": before}),
        json!({"workflowName": "ci", "headSha": sha('c'), "conclusion": "failure", "createdAt": t(0, 5)}),
    ];
    assert!(health(&runs, none, none, &aliased).tripped);

    for (commit, matched_by) in [
        (
            json!({"sha": sha('d'), "revertedSha": sha('c')}),
            Some("structured-sha"),
        ),
        (
            json!({"sha": sha('d'), "revertedPrNumber": 77}),
            Some("structured-pr"),
        ),
        (
            json!({"sha": sha('d'), "commit": {"message": format!("Revert x\n\nThis reverts commit {}.", sha('c'))}}),
            Some("git-revert-trailer"),
        ),
        (
            json!({"sha": sha('d'), "title": "Revert \"Fix (#77)\""}),
            Some("github-revert-header"),
        ),
        (
            json!({"sha": sha('d'), "title": "Revert \"Other (#99)\""}),
            None,
        ),
    ] {
        let h = health(none, std::slice::from_ref(&commit), none, &watched);
        match matched_by {
            Some(m) => {
                assert_eq!(h.trigger.as_deref(), Some("revert-detected"), "{commit}");
                assert_eq!(h.evidence.unwrap()["matchedBy"], m);
            }
            None => assert!(!h.tripped, "{commit}"),
        }
    }

    let reopened = [
        json!(10),
        json!({"number": 10}),
        json!({"number": 11, "state": " open "}),
    ];
    let h = health(none, none, &reopened, &watched);
    assert_eq!(h.trigger.as_deref(), Some("reopened-issues"));
    assert_eq!(h.evidence.unwrap()["issues"], json!([10, 11]));
    for reopened in [
        vec![json!(10), json!(12)],
        vec![json!({"number": 11, "state": "closed"}), json!(10)],
        vec![json!({"id": 11}), json!(10)],
    ] {
        assert!(
            !health(none, none, &reopened, &watched).tripped,
            "{reopened:?}"
        );
    }
    let malformed = vec![json!({"mergeSha": sha('c'), "closedIssues": ["x"]})];
    assert!(health(none, none, &[json!(5), json!(6)], &malformed).tripped);
    let empty = vec![json!({"mergeSha": sha('c'), "closedIssues": []})];
    assert!(!health(none, none, &[json!(5), json!(6)], &empty).tripped);
    assert!(!health(&lint, none, none, &[]).tripped);
    assert!(check_post_merge_health(&PostMergeHealthInput {
        watched_merges: &watched,
        base_ci_runs: none,
        recent_commits: none,
        reopened_issues: none,
        reopen_threshold: 0,
    })
    .is_err());
}

/// B4/B5: the breaker file is private and redacted; a contended lock still latches the
/// trip; an older clear loses to a newer latch; malformed or symlinked state fails closed.
#[test]
fn breaker_latch_redaction_and_fail_closed_state() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    let env = BTreeMap::new();
    let tok = format!("ghp_{}", "R".repeat(36));
    let hook = "https://hooks.slack.com/services/T000/B000/XXXXXXXXXXXXXXXXXXXXXXXX";
    let t1 = 1_700_000_000_000;
    let s = trip_circuit_breaker(
        Some(root),
        "Acme/Demo",
        Some(&format!("bad {tok}")),
        Some(&json!({"hook": hook})),
        Some(t1),
        &env,
    )
    .unwrap();
    assert_eq!(s.lock_contended, Some(false));
    let path = PathBuf::from(s.state_path.unwrap());
    let text = fs::read_to_string(&path).unwrap();
    assert!(
        !text.contains(&tok) && !text.contains("XXXXXXXXXXXXXXXXXXXXXXXX"),
        "{text}"
    );
    assert_eq!(
        fs::metadata(&path).unwrap().permissions().mode() & 0o777,
        0o600
    );
    assert!(
        read_breaker_state(Some(root), "acme/demo", &env)
            .unwrap()
            .active
    );

    let lock = path.to_string_lossy().replace(".breaker.json", ".lock");
    fs::write(&lock, "held").unwrap();
    let t2 = t1 + 60_000;
    let s =
        trip_circuit_breaker(Some(root), "acme/demo", Some("again"), None, Some(t2), &env).unwrap();
    assert_eq!(s.lock_contended, Some(true));
    fs::remove_file(&lock).unwrap();
    clear_breaker_state(Some(root), "acme/demo", Some(t2 - 1000), &env).unwrap();
    assert!(
        read_breaker_state(Some(root), "acme/demo", &env)
            .unwrap()
            .active,
        "older clear must lose"
    );
    clear_breaker_state(Some(root), "acme/demo", Some(t2 + 1000), &env).unwrap();
    assert!(
        !read_breaker_state(Some(root), "acme/demo", &env)
            .unwrap()
            .active
    );

    let mut sticky: Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
    sticky["stickyAuto"] = json!(true);
    fs::write(&path, sticky.to_string()).unwrap();
    assert!(
        read_breaker_state(Some(root), "acme/demo", &env)
            .unwrap()
            .active
    );

    let other = TempDir::new().unwrap();
    let real = TempDir::new().unwrap();
    symlink(real.path(), other.path().join("breaker")).unwrap();
    assert!(
        read_breaker_state(Some(other.path()), "acme/demo", &env)
            .unwrap()
            .active
    );
    assert!(
        trip_circuit_breaker(Some(other.path()), "acme/demo", None, None, Some(t1), &env).is_err()
    );
    for bad in ["", "acme/\ndemo"] {
        assert!(
            read_breaker_state(Some(root), bad, &env).is_err(),
            "{bad:?}"
        );
    }
}

// ---------------------------------------------------------------------------
// workflow-and-redaction.test.mjs: WORKFLOW.md loading and validation
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// playbook-evals.test.mjs: replay the frozen review fixtures in place
// ---------------------------------------------------------------------------

fn playbook_eval(id: &str) -> Value {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../fixtures/playbook-evals")
        .join(format!("{id}.json"));
    serde_json::from_str(&fs::read_to_string(p).unwrap()).unwrap()
}

// ---------------------------------------------------------------------------
// claims-and-trust.test.mjs
// ---------------------------------------------------------------------------

use pdd_autopilot::breaker::iso_from_ms;
use pdd_autopilot::claims::{
    acquire_local_tick_lock, claim_issue, detect_dependency_cycles, fetch_blocked_by,
    format_claim_comment, is_trusted_collaborator, link_blocked_by, parse_claim_marker,
    release_local_tick_lock, resolve_bundle_claim, ClaimRecord, NativeGhClient,
};

const HOUR: i64 = 3_600_000;
const T0: i64 = 1_795_000_000_000;

/// One issue with a claim-label timeline and comments; mutations are recorded.
struct IssueGh {
    clock: Mutex<i64>,
    timeline: Mutex<Vec<Value>>,
    comments: Mutex<Vec<Value>>,
    next: Mutex<u64>,
    muts: Mutex<Vec<(String, String)>>,
    actor: &'static str,
}

impl IssueGh {
    fn new(actor: &'static str) -> Self {
        Self {
            clock: Mutex::new(T0),
            timeline: Mutex::new(Vec::new()),
            comments: Mutex::new(Vec::new()),
            next: Mutex::new(1000),
            muts: Mutex::new(Vec::new()),
            actor,
        }
    }

    fn id(&self) -> u64 {
        let mut n = self.next.lock().unwrap();
        *n += 1;
        *n
    }
}

impl GhClient for IssueGh {
    fn rest(&self, method: &str, path: &str, body: Option<&Value>) -> Result<Value, GhApiError> {
        let now = iso_from_ms(*self.clock.lock().unwrap());
        let (base, query) = path.split_once('?').unwrap_or((path, ""));
        if method != "GET" {
            self.muts.lock().unwrap().push((method.into(), base.into()));
        }
        let first_page = !query.contains("page=") || query.ends_with("page=1");
        match method {
            "GET" if base.ends_with("/permission") => Ok(
                json!({"permission": "write", "user": {"login": base.split('/').nth(4).unwrap_or("")}}),
            ),
            "GET" if base.ends_with("/timeline") => Ok(if first_page {
                Value::Array(self.timeline.lock().unwrap().clone())
            } else {
                json!([])
            }),
            "GET" if base.ends_with("/comments") => Ok(if first_page {
                Value::Array(self.comments.lock().unwrap().clone())
            } else {
                json!([])
            }),
            "POST" if base.ends_with("/labels") => {
                let id = self.id();
                self.timeline.lock().unwrap().push(json!({"id": id, "event": "labeled", "label": {"name": "pdd:working"}, "actor": {"login": self.actor}, "created_at": now}));
                Ok(json!([{"name": "pdd:working"}]))
            }
            "POST" if base.ends_with("/comments") => {
                let c = json!({"id": self.id(), "body": body.unwrap()["body"], "user": {"login": self.actor}, "created_at": now, "updated_at": now});
                self.comments.lock().unwrap().push(c.clone());
                Ok(c)
            }
            "PATCH" => {
                let id = base.rsplit('/').next().unwrap().to_string();
                for c in self.comments.lock().unwrap().iter_mut() {
                    if c["id"] == id.parse::<u64>().unwrap_or(0) {
                        c["body"] = body.unwrap()["body"].clone();
                        c["updated_at"] = json!(now);
                    }
                }
                Ok(json!({"id": id}))
            }
            "DELETE" if base.contains("/labels/") => {
                let id = self.id();
                self.timeline.lock().unwrap().push(json!({"id": id, "event": "unlabeled", "label": {"name": "pdd:working"}, "actor": {"login": self.actor}, "created_at": now}));
                Ok(json!({}))
            }
            _ => Ok(json!({})),
        }
    }
}

struct GraphGh {
    reply: Result<Value, String>,
    calls: Mutex<Vec<Value>>,
}

impl GhClient for GraphGh {
    fn rest(&self, _m: &str, path: &str, _b: Option<&Value>) -> Result<Value, GhApiError> {
        panic!("unexpected REST call {path}");
    }

    fn graphql(&self, _query: &str, variables: &Value) -> Result<Value, GhApiError> {
        self.calls.lock().unwrap().push(variables.clone());
        self.reply
            .clone()
            .map_err(|m| GhApiError::new(m, Some(502), "x"))
    }
}

// ---------------------------------------------------------------------------
// providers-and-runner.test.mjs
// ---------------------------------------------------------------------------

use pdd_autopilot::providers::{parse_provider_output, run_provider, RunProviderOptions};
use pdd_autopilot::runner::{
    run_stage_in_worktree, FailureClassification, RunStageOptions, StageRunResult,
};
use pdd_autopilot::workflow::ProviderConfig;
use std::time::{Duration, Instant};

fn sh_provider(script: &str, extra: &[&str]) -> ProviderConfig {
    let mut cmd = vec![
        "/bin/sh".to_string(),
        "-c".into(),
        script.into(),
        "sh".into(),
    ];
    cmd.extend(extra.iter().map(|s| (*s).to_string()));
    ProviderConfig {
        family: "custom".into(),
        cmd: cmd.clone(),
        read_only_cmd: cmd,
        prompt_via: "stdin".into(),
        model: String::new(),
        account_pool: "none".into(),
    }
}

fn run_stage(
    dir: &Path,
    pc: &ProviderConfig,
    cfg: &WorkflowConfig,
    timeout: u64,
    stall: Option<u64>,
) -> StageRunResult {
    let mut env = BTreeMap::new();
    env.insert("PATH".to_string(), "/usr/bin:/bin".to_string());
    env.insert("HOME".to_string(), dir.to_string_lossy().into_owned());
    run_stage_in_worktree(&RunStageOptions {
        stage: "SOLVE",
        worktree_path: dir,
        provider_name: "custom",
        provider_config: pc,
        read_only: false,
        prompt: "go",
        config: cfg,
        state_root: Some(dir),
        env: &env,
        model_override: None,
        log_file_path: None,
        timeout_ms_override: Some(timeout),
        stall_timeout_ms_override: stall,
        now_override_ms: None,
    })
    .unwrap()
}

/// True while `/proc/<pid>` shows a live (non-zombie) process; waits up to 2 s.
fn still_alive(pid: u32) -> bool {
    let deadline = Instant::now() + Duration::from_secs(2);
    loop {
        let alive = fs::read_to_string(format!("/proc/{pid}/stat"))
            .map(|s| !s.rsplit(") ").next().unwrap_or("").starts_with('Z'))
            .unwrap_or(false);
        if !alive || Instant::now() > deadline {
            return alive;
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

fn read_pid(file: &Path) -> u32 {
    let deadline = Instant::now() + Duration::from_secs(2);
    loop {
        if let Some(pid) = fs::read_to_string(file)
            .ok()
            .and_then(|s| s.trim().parse().ok())
        {
            return pid;
        }
        assert!(Instant::now() < deadline, "no pid in {}", file.display());
        std::thread::sleep(Duration::from_millis(20));
    }
}

// ---------------------------------------------------------------------------
// cli-and-ledger.test.mjs: tick outcomes, CLI flags, workpad and ledger
// ---------------------------------------------------------------------------

use pdd_autopilot::cli::{
    run_autopilot_command, AutopilotCommandInput, AutopilotFlag, StageRunnerFn,
};
use pdd_autopilot::ledger::{
    append_ledger_entry, format_workpad_comment, read_ledger, WORKPAD_HEADER,
};

/// A repo whose `origin` URL names github.com/org/repo, with pushes going to a local bare
/// origin, and a WORKFLOW.md that trusts `alice` and runs `true` as the verify command.
fn tick_repo(mode: &str) -> (TempDir, PathBuf) {
    let wf = read_bundled_playbook("WORKFLOW.md")
        .unwrap()
        .replace("mode: observe", &format!("mode: {mode}"))
        .replace("label: pdd:autopilot", "label: pdd:auto")
        .replace("verify_command: \"\"", "verify_command: \"true\"")
        .replace("trusted_users: []", "trusted_users:\n  - alice")
        .replace("default: agy", "default: codex");
    let (tmp, repo, origin) =
        repo_with_origin("main", &[("WORKFLOW.md", &wf), ("app.txt", "hello\n")]);
    git(
        &repo,
        &[
            "remote",
            "set-url",
            "origin",
            "https://github.com/org/repo.git",
        ],
    );
    git(
        &repo,
        &[
            "remote",
            "set-url",
            "--push",
            "origin",
            origin.to_str().unwrap(),
        ],
    );
    (tmp, repo)
}

struct TickGh {
    issues: Vec<Value>,
    comments: Mutex<BTreeMap<u64, Vec<Value>>>,
    timeline: Mutex<BTreeMap<u64, Vec<Value>>>,
    next: Mutex<u64>,
    muts: Mutex<Vec<(String, String, Value)>>,
}

impl TickGh {
    fn new(issues: Vec<Value>) -> Self {
        Self {
            issues,
            comments: Mutex::new(BTreeMap::new()),
            timeline: Mutex::new(BTreeMap::new()),
            next: Mutex::new(500),
            muts: Mutex::new(Vec::new()),
        }
    }

    fn issue_of(path: &str) -> u64 {
        path.split("/issues/")
            .nth(1)
            .and_then(|s| s.split(['/', '?']).next())
            .and_then(|s| s.parse().ok())
            .unwrap_or(0)
    }

    fn id(&self) -> u64 {
        let mut n = self.next.lock().unwrap();
        *n += 1;
        *n
    }

    fn revoke_claim(&self, issue: u64) {
        let id = self.id();
        self.timeline
            .lock()
            .unwrap()
            .entry(issue)
            .or_default()
            .push(json!({
                "id": id, "event": "unlabeled", "label": {"name": "pdd:working"},
                "actor": {"login": "alice"}, "created_at": "2026-01-01T00:00:05Z"
            }));
    }

    fn posted(&self, method: &str, suffix: &str) -> Vec<Value> {
        let muts = self.muts.lock().unwrap();
        muts.iter()
            .filter(|m| m.0 == method && m.1.ends_with(suffix))
            .map(|m| m.2.clone())
            .collect()
    }
}

impl GhClient for TickGh {
    fn rest(&self, method: &str, path: &str, body: Option<&Value>) -> Result<Value, GhApiError> {
        if method != "GET" {
            self.muts.lock().unwrap().push((
                method.into(),
                path.into(),
                body.cloned().unwrap_or(Value::Null),
            ));
        }
        let n = Self::issue_of(path);
        Ok(match method {
            "GET" if path.contains("/issues?") => Value::Array(self.issues.clone()),
            "GET" if path.contains("/pulls?") || path.contains("/pulls/") => json!([]),
            "GET" if path.contains("/collaborators/") => {
                json!({"permission": "admin", "user": {"login": "alice"}})
            }
            "GET" if path.contains("/timeline") => Value::Array(
                self.timeline
                    .lock()
                    .unwrap()
                    .get(&n)
                    .cloned()
                    .unwrap_or_default(),
            ),
            "GET" if path.contains("/comments") => Value::Array(
                self.comments
                    .lock()
                    .unwrap()
                    .get(&n)
                    .cloned()
                    .unwrap_or_default(),
            ),
            "POST" if path.ends_with("/labels") => {
                let id = self.id();
                self.timeline
                    .lock()
                    .unwrap()
                    .entry(n)
                    .or_default()
                    .push(json!({
                        "id": id, "event": "labeled", "label": {"name": "pdd:working"},
                        "actor": {"login": "alice"}, "created_at": "2026-01-01T00:00:00Z"
                    }));
                json!([{"name": "pdd:working"}])
            }
            "POST" if path.ends_with("/comments") => {
                let c = json!({"id": self.id(), "body": body.unwrap()["body"], "user": {"login": "alice"}, "created_at": "2026-01-01T00:00:01Z"});
                self.comments
                    .lock()
                    .unwrap()
                    .entry(n)
                    .or_default()
                    .push(c.clone());
                c
            }
            "POST" if path.ends_with("/pulls") => {
                json!({"number": 101, "html_url": "https://github.com/org/repo/pull/101"})
            }
            _ => json!({}),
        })
    }

    fn graphql(&self, query: &str, _variables: &Value) -> Result<Value, GhApiError> {
        Ok(if query.contains("blockedBy") {
            json!({"data": {"repository": {"issue": {"blockedBy": {"pageInfo": {"hasNextPage": false}, "nodes": []}}}}})
        } else {
            json!({"data": {"repository": {"pullRequests": {"nodes": []}}}})
        })
    }
}

fn stage_ok(stage: &str, provider: &str, read_only: bool, out: Value) -> StageRunResult {
    StageRunResult {
        ok: true,
        stage: stage.into(),
        provider: provider.into(),
        read_only,
        exit_code: Some(0),
        exit_signal: None,
        timed_out: false,
        stalled: false,
        aborted: false,
        output_limit_exceeded: false,
        cap_exceeded: None,
        duration_ms: 1,
        parsed: None,
        text: out.to_string(),
        json: Some(out),
        stdout: String::new(),
        stderr: String::new(),
        error: None,
        failure: None,
        skipped_credit_count: 0,
    }
}

fn issue(n: u64) -> Value {
    json!({"number": n, "node_id": format!("I_{n}"), "state": "open", "title": "Add greeting", "body": "Append world", "labels": [{"name": "pdd:auto"}]})
}

fn flags(pairs: &[(&str, &str)]) -> BTreeMap<String, AutopilotFlag> {
    let mut f = BTreeMap::from([("json".to_string(), AutopilotFlag::Bool(true))]);
    for (k, v) in pairs {
        let val = if v.is_empty() {
            AutopilotFlag::Bool(true)
        } else {
            AutopilotFlag::Text((*v).into())
        };
        f.insert((*k).into(), val);
    }
    f
}

fn autopilot(
    sub: &str,
    args: &[String],
    fl: &BTreeMap<String, AutopilotFlag>,
    repo: &Path,
    state: &Path,
    gh: Option<&dyn GhClient>,
    runner: Option<&StageRunnerFn<'_>>,
) -> (i32, Value) {
    let env = base_env();
    let avail = vec!["codex".to_string(), "claude".to_string()];
    let r = run_autopilot_command(&AutopilotCommandInput {
        subcommand: sub,
        args,
        flags: fl,
        cwd: repo,
        env: &env,
        state_root: Some(state),
        base_ref: Some("main"),
        now_override_ms: Some(1_700_000_010_000),
        gh,
        stage_runner: runner,
        pdd_bin: None,
        available_providers: Some(&avail),
        skip_live_health: true,
    });
    (r.exit_code, r.json.unwrap_or(Value::Null))
}

fn commit_in(wt: &Path, rel: &str, body: &str) {
    write(wt, rel, body);
    git(wt, &["add", rel]);
    git(wt, &["commit", "-q", "-m", rel]);
}

// ---------------------------------------------------------------------------
// parallel-scheduler.test.mjs: resource presets, precedence and headroom
// ---------------------------------------------------------------------------

use pdd_autopilot::parallel::{
    evaluate_machine_headroom_with_obs, extract_touched_files, has_file_conflict,
    resolve_limits_for_repo, MachineObservation, ResourceLimits, WorkerScope,
};
use pdd_autopilot::workflow::WorkflowResources;
use std::io::Write as _;

// ---------------------------------------------------------------------------
// metrics.test.mjs: the WORKFLOW.md `metrics:` block
// ---------------------------------------------------------------------------
