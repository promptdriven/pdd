use pdd_autopilot::claims::{GhApiError, GhClient};
use pdd_autopilot::cli::{
    run_autopilot_command, AutopilotCommandInput, AutopilotFlag, StageRunnerFn,
};
use pdd_autopilot::ledger::{
    append_ledger_entry, format_workpad_comment, read_ledger, should_skip_handled_issue,
    validate_cluster_plan, WORKPAD_HEADER,
};
use pdd_autopilot::runner::StageRunResult;
use pdd_autopilot::workflow::read_bundled_playbook;
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::Path;
use std::process::Command;
use std::sync::Mutex;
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
        "git {:?} failed: stdout={} stderr={}",
        args,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn init_test_repo(mode: &str) -> (TempDir, std::path::PathBuf) {
    let tmp = TempDir::new().unwrap();
    let origin = tmp.path().join("origin.git");
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&origin).unwrap();
    fs::create_dir_all(&repo).unwrap();
    run_git(&origin, &["init", "--bare", "-b", "main"]);
    run_git(&repo, &["init", "-b", "main"]);
    // Use real local origin first to push, then set github URL for pinned repo?
    // Wait: worktree creation fetches from origin, so use a real local bare origin AND push,
    // or test commands that need github URL with origin set to https://github.com/org/repo.git
    // Wait: let's check how create_issue_worktree fetches! It uses `origin/<base>` already present!
    run_git(
        &repo,
        &["remote", "add", "origin", origin.to_str().unwrap()],
    );
    let wf = read_bundled_playbook("WORKFLOW.md")
        .unwrap()
        .replace("mode: observe", &format!("mode: {mode}"))
        .replace("label: pdd:autopilot", "label: pdd:auto")
        .replace("verify_command: \"\"", "verify_command: \"true\"")
        .replace("trusted_users: []", "trusted_users:\n  - alice")
        .replace("default: agy", "default: codex");
    fs::write(repo.join("WORKFLOW.md"), wf).unwrap();
    fs::write(repo.join("app.txt"), "hello\n").unwrap();
    run_git(&repo, &["add", "."]);
    run_git(&repo, &["commit", "-m", "initial"]);
    run_git(&repo, &["push", "-u", "origin", "main"]);
    // Point origin URL to a GitHub pinned URL while keeping refs/remotes/origin/main intact!
    run_git(
        &repo,
        &[
            "remote",
            "set-url",
            "origin",
            "https://github.com/org/repo.git",
        ],
    );
    (tmp, repo)
}

#[test]
fn workpad_ledger_and_cluster_plan_invariants() {
    let wp = format_workpad_comment(
        &json!({
            "issue": 12,
            "mode": "observe",
            "stage": "solve",
            "status": "pr-opened",
            "checks": "ok\n## PDD Autopilot Workpad\nspoof ghp_1234567890abcdefghijklmnop1234567890"
        }),
        &[],
    );
    assert!(wp.starts_with(WORKPAD_HEADER));
    assert!(!wp.contains("ghp_1234567890"));
    assert_eq!(
        wp.lines().filter(|l| l.starts_with(WORKPAD_HEADER)).count(),
        1
    );
    assert!(wp.contains("### PDD Autopilot Workpad"));

    assert!(should_skip_handled_issue(&[json!({
        "body": "## PDD Autopilot Workpad\n- **Status:** `needs-person`\n"
    })]));
    assert!(!should_skip_handled_issue(&[json!({
        "body": "## PDD Autopilot Workpad\n- **Status:** `working`\n"
    })]));

    // Ledger append + read + 0o600 permissions + symlink refusal
    let tmp = TempDir::new().unwrap();
    let env = BTreeMap::new();
    let mut entry = Map::new();
    entry.insert("event".into(), json!("tick"));
    entry.insert("note".into(), json!("ok"));
    let (path, _) = append_ledger_entry(
        Some(tmp.path()),
        "org/repo",
        &entry,
        Some(1_700_000_000_000),
        &env,
        &[],
    )
    .expect("append ledger");
    assert_eq!(
        fs::metadata(&path).unwrap().permissions().mode() & 0o777,
        0o600
    );
    let rows = read_ledger(Some(tmp.path()), "org/repo", 10, &env).expect("read ledger");
    assert_eq!(rows.len(), 1);

    let sym_dir = TempDir::new().unwrap();
    let victim = sym_dir.path().join("victim");
    fs::write(&victim, "untouched").unwrap();
    let ledger_dir = sym_dir.path().join("ledger");
    fs::create_dir_all(&ledger_dir).unwrap();
    symlink(&victim, ledger_dir.join(path.file_name().unwrap())).unwrap();
    assert!(
        append_ledger_entry(Some(sym_dir.path()), "org/repo", &entry, None, &env, &[]).is_err()
    );
    assert_eq!(fs::read_to_string(&victim).unwrap(), "untouched");

    // Cluster plan validation (0.1.57 5-bucket schema)
    let valid_plan = json!({
        "independent": [{ "issue": 1 }],
        "bundles": [{ "parent": 4, "children": [5], "reason": "shared" }],
        "dependencies": [{ "issue": 3, "blocked_by": [2], "reason": "order" }],
        "needs_person": [],
        "duplicates": []
    });
    let vp = validate_cluster_plan(&valid_plan).expect("valid cluster plan");
    assert_eq!(vp.edges, vec![(3, 2)]);
    assert_eq!(vp.bundle_edges, vec![(5, 4)]);

    // Cycle rejected
    let cycle_plan = json!({
        "independent": [],
        "bundles": [],
        "dependencies": [
            { "issue": 1, "blocked_by": [2] },
            { "issue": 2, "blocked_by": [1] }
        ],
        "needs_person": [],
        "duplicates": []
    });
    assert!(validate_cluster_plan(&cycle_plan).is_err());
}

struct E2eGh {
    issues: Mutex<Vec<Value>>,
    pulls: Mutex<Vec<Value>>,
    comments: Mutex<BTreeMap<u64, Vec<Value>>>,
    timeline: Mutex<BTreeMap<u64, Vec<Value>>>,
    next_id: Mutex<u64>,
    graphql_calls: Mutex<Vec<String>>,
    mutations: Mutex<Vec<(String, String)>>,
    review_threads: Mutex<Value>,
    last_head_sha: Mutex<String>,
}

impl E2eGh {
    fn new(issues: Vec<Value>, pulls: Vec<Value>) -> Self {
        Self {
            issues: Mutex::new(issues),
            pulls: Mutex::new(pulls),
            comments: Mutex::new(BTreeMap::new()),
            timeline: Mutex::new(BTreeMap::new()),
            next_id: Mutex::new(500),
            graphql_calls: Mutex::new(Vec::new()),
            mutations: Mutex::new(Vec::new()),
            last_head_sha: Mutex::new(String::new()),
            review_threads: Mutex::new(json!({
                "data": { "repository": { "pullRequest": { "reviewThreads": {
                    "pageInfo": { "hasNextPage": false },
                    "nodes": []
                }}}}
            })),
        }
    }

    fn alloc_id(&self) -> u64 {
        let mut n = self.next_id.lock().unwrap();
        *n += 1;
        *n
    }
}

impl GhClient for E2eGh {
    fn rest(&self, method: &str, path: &str, body: Option<&Value>) -> Result<Value, GhApiError> {
        if method != "GET" {
            self.mutations
                .lock()
                .unwrap()
                .push((method.to_string(), path.to_string()));
        }
        if method == "GET" && path.contains("/issues?") {
            return Ok(Value::Array(self.issues.lock().unwrap().clone()));
        }
        if method == "GET" && path.contains("/pulls?") {
            return Ok(Value::Array(self.pulls.lock().unwrap().clone()));
        }
        if method == "GET" && path.contains("/pulls/") && path.contains("/comments") {
            return Ok(json!([]));
        }
        if method == "GET" && path.ends_with("/pulls/101") {
            let head_sha = self.last_head_sha.lock().unwrap().clone();
            return Ok(json!({
                "number": 101,
                "state": "open",
                "draft": false,
                "merged": false,
                "mergeable": true,
                "mergeable_state": "clean",
                "head": { "sha": head_sha, "repo": { "full_name": "org/repo" } },
                "base": { "ref": "main", "repo": { "full_name": "org/repo" } }
            }));
        }
        if method == "GET" && path.contains("/commits/") && path.contains("/check-runs") {
            return Ok(json!({
                "check_runs": [{ "name": "ci", "status": "completed", "conclusion": "failure", "id": 1 }]
            }));
        }
        if method == "GET" && path.contains("/collaborators/") {
            return Ok(json!({ "permission": "admin", "user": { "login": "alice" } }));
        }
        if method == "GET" && path.contains("/issues/") && path.contains("/timeline") {
            let num: u64 = path
                .split("/issues/")
                .nth(1)
                .and_then(|s| s.split('/').next())
                .and_then(|s| s.parse().ok())
                .unwrap_or(0);
            return Ok(Value::Array(
                self.timeline
                    .lock()
                    .unwrap()
                    .get(&num)
                    .cloned()
                    .unwrap_or_default(),
            ));
        }
        if method == "GET" && path.contains("/issues/") && path.contains("/comments") {
            let num: u64 = path
                .split("/issues/")
                .nth(1)
                .and_then(|s| s.split('/').next())
                .and_then(|s| s.parse().ok())
                .unwrap_or(0);
            return Ok(Value::Array(
                self.comments
                    .lock()
                    .unwrap()
                    .get(&num)
                    .cloned()
                    .unwrap_or_default(),
            ));
        }
        if method == "POST" && path.contains("/issues/") && path.ends_with("/labels") {
            let num: u64 = path
                .split("/issues/")
                .nth(1)
                .and_then(|s| s.split('/').next())
                .and_then(|s| s.parse().ok())
                .unwrap_or(0);
            let eid = self.alloc_id();
            self.timeline
                .lock()
                .unwrap()
                .entry(num)
                .or_default()
                .push(json!({
                    "id": eid,
                    "event": "labeled",
                    "label": { "name": "pdd:working" },
                    "actor": { "login": "alice" },
                    "created_at": "2026-01-01T00:00:00Z"
                }));
            return Ok(json!([{ "name": "pdd:working" }]));
        }
        if method == "DELETE" && path.contains("/labels/") {
            return Ok(json!({}));
        }
        if method == "POST" && path.contains("/issues/") && path.ends_with("/comments") {
            let num: u64 = path
                .split("/issues/")
                .nth(1)
                .and_then(|s| s.split('/').next())
                .and_then(|s| s.parse().ok())
                .unwrap_or(0);
            let cid = self.alloc_id();
            let text = body
                .and_then(|b| b.get("body"))
                .and_then(Value::as_str)
                .unwrap_or("");
            let c = json!({ "id": cid, "body": text, "user": { "login": "alice" }, "created_at": "2026-01-01T00:00:01Z" });
            self.comments
                .lock()
                .unwrap()
                .entry(num)
                .or_default()
                .push(c.clone());
            return Ok(c);
        }
        if method == "PATCH" && path.contains("/issues/comments/") {
            return Ok(json!({ "id": 1 }));
        }
        if method == "POST" && path.ends_with("/pulls") {
            let pr = json!({
                "number": 101,
                "html_url": "https://github.com/org/repo/pull/101"
            });
            return Ok(pr);
        }
        Ok(json!({}))
    }

    fn graphql(&self, query: &str, _variables: &Value) -> Result<Value, GhApiError> {
        self.graphql_calls.lock().unwrap().push(query.to_string());
        if query.contains("blockedBy") {
            return Ok(json!({
                "data": { "repository": { "issue": { "blockedBy": {
                    "pageInfo": { "hasNextPage": false },
                    "nodes": []
                }}}}
            }));
        }
        if query.contains("addBlockedBy") {
            return Ok(json!({
                "data": {
                    "addBlockedBy": {
                        "issue": { "id": "I_2", "number": 2 },
                        "blockingIssue": { "id": "I_1", "number": 1 }
                    }
                }
            }));
        }
        if query.contains("reviewThreads") {
            return Ok(self.review_threads.lock().unwrap().clone());
        }
        Ok(json!({}))
    }
}

fn ok_stage(stage: &str, provider: &str, read_only: bool, out_json: Value) -> StageRunResult {
    StageRunResult {
        ok: true,
        stage: stage.to_string(),
        provider: provider.to_string(),
        read_only,
        exit_code: Some(0),
        exit_signal: None,
        timed_out: false,
        stalled: false,
        aborted: false,
        output_limit_exceeded: false,
        cap_exceeded: None,
        duration_ms: 10,
        parsed: None,
        text: out_json.to_string(),
        json: Some(out_json),
        stdout: String::new(),
        stderr: String::new(),
        error: None,
        failure: None,
        skipped_credit_count: 0,
    }
}

#[test]
fn cli_subcommands_eject_start_status_stop_cluster_tick_land_investigate() {
    let (_tmp, repo) = init_test_repo("observe");
    let state_dir = TempDir::new().unwrap();
    let mut env = BTreeMap::new();
    env.insert(
        "PATH".to_string(),
        std::env::var("PATH").unwrap_or_default(),
    );
    let avail = vec!["codex".to_string(), "claude".to_string()];

    // 1. eject
    let mut flags = BTreeMap::new();
    flags.insert("json".into(), AutopilotFlag::Bool(true));
    let r_ej = run_autopilot_command(&AutopilotCommandInput {
        subcommand: "eject",
        args: &["LAND.md".into()],
        flags: &flags,
        cwd: &repo,
        env: &env,
        state_root: Some(state_dir.path()),
        base_ref: Some("main"),
        now_override_ms: Some(1_700_000_000_000),
        gh: None,
        stage_runner: None,
        pdd_bin: None,
        available_providers: Some(&avail),
        skip_live_health: true,
    });
    assert_eq!(r_ej.exit_code, 0);
    assert!(repo.join(".pdd/autopilot/LAND.md").exists());

    // 2. start refuses --mode auto when WORKFLOW.md says observe
    let mut auto_flags = flags.clone();
    auto_flags.insert("mode".into(), AutopilotFlag::Text("auto".into()));
    let r_bad_start = run_autopilot_command(&AutopilotCommandInput {
        subcommand: "start",
        args: &[],
        flags: &auto_flags,
        cwd: &repo,
        env: &env,
        state_root: Some(state_dir.path()),
        base_ref: Some("main"),
        now_override_ms: Some(1_700_000_000_000),
        gh: None,
        stage_runner: None,
        pdd_bin: None,
        available_providers: Some(&avail),
        skip_live_health: true,
    });
    assert_eq!(r_bad_start.exit_code, 2);

    // start in observe succeeds, status sees running=true, stop sets running=false
    let r_start = run_autopilot_command(&AutopilotCommandInput {
        subcommand: "start",
        args: &[],
        flags: &flags,
        cwd: &repo,
        env: &env,
        state_root: Some(state_dir.path()),
        base_ref: Some("main"),
        now_override_ms: Some(1_700_000_000_000),
        gh: None,
        stage_runner: None,
        pdd_bin: None,
        available_providers: Some(&avail),
        skip_live_health: true,
    });
    assert_eq!(r_start.exit_code, 0);

    let r_status = run_autopilot_command(&AutopilotCommandInput {
        subcommand: "status",
        args: &[],
        flags: &flags,
        cwd: &repo,
        env: &env,
        state_root: Some(state_dir.path()),
        base_ref: Some("main"),
        now_override_ms: Some(1_700_000_001_000),
        gh: None,
        stage_runner: None,
        pdd_bin: None,
        available_providers: Some(&avail),
        skip_live_health: true,
    });
    assert_eq!(r_status.exit_code, 0);
    assert_eq!(
        r_status.json.as_ref().unwrap()["runner"]["running"],
        json!(true)
    );

    let r_stop = run_autopilot_command(&AutopilotCommandInput {
        subcommand: "stop",
        args: &[],
        flags: &flags,
        cwd: &repo,
        env: &env,
        state_root: Some(state_dir.path()),
        base_ref: Some("main"),
        now_override_ms: Some(1_700_000_002_000),
        gh: None,
        stage_runner: None,
        pdd_bin: None,
        available_providers: Some(&avail),
        skip_live_health: true,
    });
    assert_eq!(r_stop.exit_code, 0);

    // 3. cluster read-only and --apply
    let issues = vec![
        json!({ "number": 1, "node_id": "I_1", "state": "open", "title": "Base schema", "body": "First", "labels": [{ "name": "pdd:auto" }] }),
        json!({ "number": 2, "node_id": "I_2", "state": "open", "title": "Follow-up", "body": "Depends on #1", "labels": [{ "name": "pdd:auto" }] }),
    ];
    let gh_cluster = E2eGh::new(issues.clone(), Vec::new());
    let cluster_runner: &StageRunnerFn<'_> = &|stage, _pb, _wt, prov, ro, _payload| {
        Ok(ok_stage(
            stage,
            prov,
            ro,
            json!({
                "independent": [],
                "bundles": [],
                "dependencies": [{ "issue": 2, "blocked_by": [1], "reason": "needs schema" }],
                "needs_person": [],
                "duplicates": []
            }),
        ))
    };
    let mut apply_flags = flags.clone();
    apply_flags.insert("apply".into(), AutopilotFlag::Bool(true));
    let r_cl = run_autopilot_command(&AutopilotCommandInput {
        subcommand: "cluster",
        args: &[],
        flags: &apply_flags,
        cwd: &repo,
        env: &env,
        state_root: Some(state_dir.path()),
        base_ref: Some("main"),
        now_override_ms: Some(1_700_000_003_000),
        gh: Some(&gh_cluster),
        stage_runner: Some(cluster_runner),
        pdd_bin: None,
        available_providers: Some(&avail),
        skip_live_health: true,
    });
    assert_eq!(r_cl.exit_code, 0, "cluster stderr: {}", r_cl.stderr);
    assert!(gh_cluster
        .graphql_calls
        .lock()
        .unwrap()
        .iter()
        .any(|q| q.contains("addBlockedBy")));

    // 4. tick dry-run performs ZERO GitHub mutations
    let gh_dry = E2eGh::new(issues.clone(), Vec::new());
    let mut dry_flags = flags.clone();
    dry_flags.insert("dry-run".into(), AutopilotFlag::Bool(true));
    let dry_classify: &StageRunnerFn<'_> = &|stage, _pb, _wt, prov, ro, _payload| {
        Ok(ok_stage(
            stage,
            prov,
            ro,
            json!({ "class": "ready", "mode": "small-change", "reason": "ok" }),
        ))
    };
    let r_dry = run_autopilot_command(&AutopilotCommandInput {
        subcommand: "tick",
        args: &[],
        flags: &dry_flags,
        cwd: &repo,
        env: &env,
        state_root: Some(state_dir.path()),
        base_ref: Some("main"),
        now_override_ms: Some(1_700_000_004_000),
        gh: Some(&gh_dry),
        stage_runner: Some(dry_classify),
        pdd_bin: None,
        available_providers: Some(&avail),
        skip_live_health: true,
    });
    assert_eq!(r_dry.exit_code, 0);
    assert!(
        gh_dry.mutations.lock().unwrap().is_empty(),
        "dry-run mutated GH!"
    );

    // 5. tick PR shepherding (LAND.md dry-run) when no eligible issues exist but a failing PR exists
    let head_sha: String = std::iter::repeat_n('e', 40).collect();
    let failing_pr = json!({
        "number": 88,
        "state": "open",
        "draft": false,
        "merged": false,
        "mergeable": true,
        "mergeable_state": "clean",
        "title": "Fix widget",
        "labels": [{ "name": "pdd:auto" }],
        "head": { "ref": "pdd/issue-88", "sha": head_sha, "repo": { "full_name": "org/repo" } },
        "base": { "ref": "main" }
    });
    let gh_land = E2eGh::new(Vec::new(), vec![failing_pr]);
    let r_land_dry = run_autopilot_command(&AutopilotCommandInput {
        subcommand: "tick",
        args: &[],
        flags: &dry_flags,
        cwd: &repo,
        env: &env,
        state_root: Some(state_dir.path()),
        base_ref: Some("main"),
        now_override_ms: Some(1_700_000_005_000),
        gh: Some(&gh_land),
        stage_runner: None,
        pdd_bin: None,
        available_providers: Some(&avail),
        skip_live_health: true,
    });
    assert_eq!(
        r_land_dry.exit_code, 0,
        "land dry-run failed: {}",
        r_land_dry.stderr
    );
    assert_eq!(
        r_land_dry.json.as_ref().unwrap()["status"],
        json!("land-dry-run")
    );
    assert_eq!(r_land_dry.json.as_ref().unwrap()["prNumber"], json!(88));

    // 6. investigate writes redacted report
    let inv_runner: &StageRunnerFn<'_> = &|stage, _pb, _wt, prov, ro, _payload| {
        Ok(ok_stage(
            stage,
            prov,
            ro,
            json!({
                "root_cause": "Missing guard",
                "evidence": ["ci run #1 failed"],
                "recommended_layer": "test",
                "recommended_fix": "Add regression test",
                "report_markdown": "# Report\nFound root cause without secret ghp_1234567890abcdefghijklmnop1234567890"
            }),
        ))
    };
    let r_inv = run_autopilot_command(&AutopilotCommandInput {
        subcommand: "investigate",
        args: &[],
        flags: &flags,
        cwd: &repo,
        env: &env,
        state_root: Some(state_dir.path()),
        base_ref: Some("main"),
        now_override_ms: Some(1_700_000_006_000),
        gh: Some(&gh_dry),
        stage_runner: Some(inv_runner),
        pdd_bin: None,
        available_providers: Some(&avail),
        skip_live_health: true,
    });
    assert_eq!(r_inv.exit_code, 0, "investigate failed: {}", r_inv.stderr);
    let inv_json = r_inv.json.as_ref().unwrap();
    let md = inv_json["report"]["report_markdown"].as_str().unwrap_or("");
    assert!(!md.contains("ghp_1234567890"));
}

#[test]
fn full_tick_classify_solve_verify_break_it_review_and_open_pr() {
    check_full_tick(false);
}

#[test]
fn no_pr_runs_verification_without_git_or_github_writes() {
    check_full_tick(true);
}

fn check_full_tick(no_pr: bool) {
    let (_tmp, repo) = init_test_repo("observe");
    let state_dir = TempDir::new().unwrap();
    let mut env = BTreeMap::new();
    env.insert(
        "PATH".to_string(),
        std::env::var("PATH").unwrap_or_default(),
    );
    let machine = state_dir.path().join("machine.json");
    fs::write(
        &machine,
        br#"{"roles":{"builder":{"cli":"codex"},"reviewer":{"cli":"codex"}}}"#,
    )
    .unwrap();
    env.insert(
        "PDD_MACHINE_CONFIG".into(),
        machine.to_string_lossy().into_owned(),
    );
    let avail = vec!["codex".to_string(), "claude".to_string()];

    // Point origin to a local bare remote for push? Actually open_or_update_pr does `git push`!
    // Wait: we want `resolve_pinned_repo` to see github.com AND push to succeed via a separate pushurl!
    let push_origin = _tmp.path().join("origin.git");
    run_git(
        &repo,
        &[
            "remote",
            "set-url",
            "--push",
            "origin",
            push_origin.to_str().unwrap(),
        ],
    );

    let issues = vec![json!({
        "number": 42,
        "node_id": "I_42",
        "state": "open",
        "title": "Add greeting line",
        "body": "Append world to app.txt",
        "labels": [{ "name": "pdd:auto" }]
    })];
    let gh = E2eGh::new(issues, Vec::new());

    let stage_runner: &StageRunnerFn<'_> = &|stage, _pb, wt, prov, ro, _payload| match stage {
        "classify" => Ok(ok_stage(
            stage,
            prov,
            ro,
            json!({
                "class": "ready",
                "mode": "small-change",
                "reason": "clear task"
            }),
        )),
        "solve" => {
            assert_eq!(prov, "codex");
            fs::write(wt.join("app.txt"), "hello\nworld\n").unwrap();
            run_git(wt, &["add", "app.txt"]);
            run_git(wt, &["commit", "-m", "Add world line"]);
            *gh.last_head_sha.lock().unwrap() = run_git(wt, &["rev-parse", "HEAD"]);
            Ok(ok_stage(
                stage,
                prov,
                ro,
                json!({ "summary": "Added world line to app.txt" }),
            ))
        }
        "break-it" => Ok(ok_stage(
            stage,
            prov,
            ro,
            json!({ "verdict": "PASS", "findings": [] }),
        )),
        "review" => Ok(ok_stage(
            stage,
            prov,
            ro,
            json!({
                "verdict": "PASS",
                "must_fix": [],
                "advisory": ["looks good"]
            }),
        )),
        other => Err(format!("unexpected stage {other}")),
    };

    let mut flags = BTreeMap::new();
    flags.insert("json".into(), AutopilotFlag::Bool(!no_pr));
    if no_pr {
        flags.insert("no-pr".into(), AutopilotFlag::Bool(true));
    }
    let reply = run_autopilot_command(&AutopilotCommandInput {
        subcommand: "tick",
        args: &[],
        flags: &flags,
        cwd: &repo,
        env: &env,
        state_root: Some(state_dir.path()),
        base_ref: Some("main"),
        now_override_ms: Some(1_700_000_010_000),
        gh: Some(&gh),
        stage_runner: Some(stage_runner),
        pdd_bin: None,
        available_providers: Some(&avail),
        skip_live_health: true,
    });
    assert_eq!(
        reply.exit_code, 0,
        "full tick failed: stdout={} stderr={}",
        reply.stdout, reply.stderr
    );
    if no_pr {
        assert!(reply.stdout.contains("Reviewer"));
        assert!(reply.stdout.contains("configured reviewer"));
        assert!(reply.stdout.contains("codex"));
    }
    let body = reply.json.expect("json reply");
    assert!(body["reviewerSelection"].is_string());
    if no_pr {
        assert_eq!(body["status"], "verified-local", "{body}");
        assert!(gh.mutations.lock().unwrap().is_empty());
        assert_eq!(
            run_git(
                &push_origin,
                &["for-each-ref", "--format=%(refname)", "refs/heads"]
            ),
            "refs/heads/main"
        );
        return;
    }
    assert_eq!(body["pr"]["number"], json!(101));
    assert_eq!(body["status"], json!("held-observe"), "body={body}");
    assert_eq!(body["mergeGate"]["action"], json!("held-observe"));
    assert!(gh
        .mutations
        .lock()
        .unwrap()
        .iter()
        .any(|(m, p)| m == "POST" && p.ends_with("/pulls")));
}

#[test]
fn land_publishes_local_repairs_without_rewriting_diverged_pr_heads() {
    for scenario in ["success", "needs-person", "unchanged", "diverged", "stale"] {
        let (tmp, repo) = init_test_repo("observe");
        let remote = tmp.path().join("origin.git");
        let branch = "pdd/topic-88";
        let head_ref = format!("refs/heads/{branch}");
        let base = run_git(&repo, &["rev-parse", "HEAD"]);
        run_git(&repo, &["checkout", "-b", branch]);
        run_git(&repo, &["commit", "--allow-empty", "-m", "open PR"]);
        let pr_head = run_git(&repo, &["rev-parse", "HEAD"]);
        run_git(
            &repo,
            &[
                "push",
                remote.to_str().unwrap(),
                &format!("HEAD:{head_ref}"),
            ],
        );
        run_git(
            &repo,
            &[
                "update-ref",
                &format!("refs/remotes/origin/{branch}"),
                &pr_head,
            ],
        );
        run_git(&repo, &["checkout", "main"]);
        run_git(
            &repo,
            &[
                "remote",
                "set-url",
                "--push",
                "origin",
                remote.to_str().unwrap(),
            ],
        );
        let gh = E2eGh::new(
            Vec::new(),
            vec![json!({
                "number": 88, "state": "open", "draft": false, "mergeable": true,
                "mergeable_state": "clean", "labels": [{"name": "pdd:auto"}],
                "head": {"ref": branch, "sha": if scenario == "stale" { &base } else { &pr_head },
                         "repo": {"full_name": "org/repo"}},
                "base": {"ref": "main"},
            })],
        );
        let repaired = Mutex::new(None);
        let stage: &StageRunnerFn<'_> = &|name, _, worktree, provider, read_only, _| {
            assert_eq!(name, "land");
            assert_ne!(scenario, "stale");
            if scenario != "unchanged" {
                if scenario == "diverged" {
                    run_git(worktree, &["reset", "--hard", &base]);
                }
                run_git(worktree, &["commit", "--allow-empty", "-m", "repair"]);
                *repaired.lock().unwrap() = Some(run_git(worktree, &["rev-parse", "HEAD"]));
            }
            let outcome = if scenario == "needs-person" {
                "needs-person"
            } else {
                "ready-to-enqueue"
            };
            Ok(ok_stage(
                name,
                provider,
                read_only,
                json!({"outcome": outcome}),
            ))
        };
        let env = std::env::vars().collect();
        let state = tmp.path().join("state");
        let flags = BTreeMap::from([("json".into(), AutopilotFlag::Bool(true))]);
        let available = ["codex".to_string()];
        let reply = run_autopilot_command(&AutopilotCommandInput {
            subcommand: "tick",
            args: &[],
            flags: &flags,
            cwd: &repo,
            env: &env,
            state_root: Some(&state),
            base_ref: Some("main"),
            now_override_ms: None,
            gh: Some(&gh),
            stage_runner: Some(stage),
            pdd_bin: None,
            available_providers: Some(&available),
            skip_live_health: true,
        });
        let published = run_git(&remote, &["rev-parse", &head_ref]);
        let data = reply.json.as_ref().unwrap();
        if scenario == "success" {
            assert_eq!(reply.exit_code, 0, "{data}");
            assert_eq!(
                Some(&published),
                repaired.lock().unwrap().as_ref(),
                "{data}"
            );
            assert_eq!(data["headSha"], published);
        } else {
            assert_eq!(published, pr_head, "{scenario}: {data}");
            if matches!(scenario, "diverged" | "stale") {
                assert_ne!(reply.exit_code, 0, "{scenario}: {data}");
            }
        }
        assert_eq!(run_git(&remote, &["rev-parse", "refs/heads/main"]), base);
        assert_eq!(
            run_git(&repo, &["worktree", "list", "--porcelain"])
                .matches("worktree ")
                .count(),
            1
        );
    }
}
