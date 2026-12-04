use pdd_autopilot::claims::{GhApiError, GhClient};
use pdd_autopilot::cli::{
    run_autopilot_command, AutopilotCommandInput, AutopilotFlag, StageRunnerFn,
};
use pdd_autopilot::parallel::{
    default_worktree_root_for, evaluate_machine_headroom_with_obs, has_file_conflict,
    read_active_workers, register_active_worker, ActiveWorkerRecord, MachineObservation,
    ResourceLimits, WorkerScope,
};
use pdd_autopilot::runner::StageRunResult;
use pdd_autopilot::workflow::read_bundled_playbook;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;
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

fn init_test_repo(max_triage: u32, max_concurrent: u32) -> (TempDir, PathBuf) {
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
    let wf = read_bundled_playbook("WORKFLOW.md")
        .unwrap()
        .replace("label: pdd:autopilot", "label: pdd:auto")
        .replace("verify_command: \"\"", "verify_command: \"true\"")
        .replace("trusted_users: []", "trusted_users:\n  - alice")
        .replace("default: agy", "default: codex")
        .replace("default: claude", "default: codex")
        .replace("reviewer: \"\"", "reviewer: claude")
        .replace(
            "max_triage_per_tick: 10",
            &format!("max_triage_per_tick: {max_triage}"),
        )
        .replace(
            "max_concurrent: 2",
            &format!("max_concurrent: {max_concurrent}"),
        );
    fs::write(repo.join("WORKFLOW.md"), wf).unwrap();
    fs::write(repo.join("app.txt"), "hello\n").unwrap();
    run_git(&repo, &["add", "."]);
    run_git(&repo, &["commit", "-m", "initial"]);
    run_git(&repo, &["push", "-u", "origin", "main"]);
    run_git(
        &repo,
        &[
            "remote",
            "set-url",
            "origin",
            "https://github.com/org/repo.git",
        ],
    );
    run_git(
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

struct ParallelGh {
    issues: Mutex<Vec<Value>>,
    open_pulls: Mutex<Vec<Value>>,
    comments: Mutex<BTreeMap<u64, Vec<Value>>>,
    timeline: Mutex<BTreeMap<u64, Vec<Value>>>,
    next_id: Mutex<u64>,
    mutations: Mutex<Vec<(String, String)>>,
}

impl ParallelGh {
    fn new(issues: Vec<Value>) -> Self {
        Self {
            issues: Mutex::new(issues),
            open_pulls: Mutex::new(Vec::new()),
            comments: Mutex::new(BTreeMap::new()),
            timeline: Mutex::new(BTreeMap::new()),
            next_id: Mutex::new(500),
            mutations: Mutex::new(Vec::new()),
        }
    }
}

impl GhClient for ParallelGh {
    fn rest(&self, method: &str, path: &str, body: Option<&Value>) -> Result<Value, GhApiError> {
        if method != "GET" {
            self.mutations
                .lock()
                .unwrap()
                .push((method.to_string(), path.to_string()));
        }
        if path.starts_with("repos/org/repo/issues?state=open") {
            return Ok(Value::Array(self.issues.lock().unwrap().clone()));
        }
        if path.starts_with("repos/org/repo/pulls?state=open") {
            return Ok(Value::Array(self.open_pulls.lock().unwrap().clone()));
        }
        if path.contains("/check-runs") {
            return Ok(json!({ "check_runs": [] }));
        }
        if path.contains("/pulls/") && path.contains("/comments") {
            return Ok(json!([]));
        }
        if method == "POST" && path == "repos/org/repo/pulls" {
            let mut id = self.next_id.lock().unwrap();
            *id += 1;
            let n = *id;
            return Ok(json!({
                "number": n,
                "html_url": format!("https://github.com/org/repo/pull/{n}")
            }));
        }
        if path.contains("/issues/") && path.ends_with("/labels") && method == "POST" {
            let num: u64 = path
                .split("/issues/")
                .nth(1)
                .unwrap()
                .split('/')
                .next()
                .unwrap()
                .parse()
                .unwrap();
            let mut id = self.next_id.lock().unwrap();
            *id += 1;
            let eid = *id;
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
                    "created_at": "2026-12-01T00:00:00Z"
                }));
            return Ok(json!([]));
        }
        if path.contains("/issues/") && path.contains("/labels/") && method == "DELETE" {
            return Ok(json!({}));
        }
        if path.contains("/issues/") && path.contains("/timeline") {
            let num: u64 = path
                .split("/issues/")
                .nth(1)
                .unwrap()
                .split('/')
                .next()
                .unwrap()
                .parse()
                .unwrap();
            let tl = self
                .timeline
                .lock()
                .unwrap()
                .get(&num)
                .cloned()
                .unwrap_or_default();
            return Ok(Value::Array(tl));
        }
        if path.contains("/issues/")
            && path.contains("/comments")
            && !path.contains("/issues/comments/")
        {
            let num: u64 = path
                .split("/issues/")
                .nth(1)
                .unwrap()
                .split('/')
                .next()
                .unwrap()
                .parse()
                .unwrap();
            if method == "GET" {
                let cs = self
                    .comments
                    .lock()
                    .unwrap()
                    .get(&num)
                    .cloned()
                    .unwrap_or_default();
                return Ok(Value::Array(cs));
            }
            if method == "POST" {
                let mut id = self.next_id.lock().unwrap();
                *id += 1;
                let cid = *id;
                let text = body
                    .and_then(|b| b.get("body"))
                    .and_then(Value::as_str)
                    .unwrap_or("");
                let c = json!({
                    "id": cid,
                    "body": text,
                    "user": { "login": "alice" },
                    "author_association": "OWNER",
                    "created_at": "2026-12-01T00:00:01Z",
                    "updated_at": "2026-12-01T00:00:01Z"
                });
                self.comments
                    .lock()
                    .unwrap()
                    .entry(num)
                    .or_default()
                    .push(c.clone());
                return Ok(c);
            }
        }
        if path.contains("/issues/comments/") && method == "PATCH" {
            let cid: u64 = path.split("/comments/").nth(1).unwrap().parse().unwrap();
            let text = body
                .and_then(|b| b.get("body"))
                .and_then(Value::as_str)
                .unwrap_or("");
            for list in self.comments.lock().unwrap().values_mut() {
                for c in list.iter_mut() {
                    if c.get("id").and_then(Value::as_u64) == Some(cid) {
                        c["body"] = json!(text);
                        return Ok(c.clone());
                    }
                }
            }
            return Ok(json!({ "id": cid, "body": text }));
        }
        if path.contains("/issues/") && method == "GET" {
            let num: u64 = path
                .split("/issues/")
                .nth(1)
                .unwrap()
                .split('?')
                .next()
                .unwrap()
                .parse()
                .unwrap();
            if let Some(iss) = self
                .issues
                .lock()
                .unwrap()
                .iter()
                .find(|i| i["number"].as_u64() == Some(num))
            {
                return Ok(iss.clone());
            }
        }
        Ok(json!({}))
    }

    fn graphql(&self, query: &str, _variables: &Value) -> Result<Value, GhApiError> {
        if query.contains("blockedBy") {
            return Ok(json!({
                "data": { "repository": { "issue": { "blockedBy": { "pageInfo": { "hasNextPage": false }, "nodes": [] } } } }
            }));
        }
        if query.contains("closingIssuesReferences") {
            return Ok(json!({
                "data": { "repository": { "pullRequests": { "nodes": [] } } }
            }));
        }
        if query.contains("reviewThreads") {
            return Ok(json!({
                "data": { "repository": { "pullRequest": { "reviewThreads": { "pageInfo": { "hasNextPage": false }, "nodes": [] } } } }
            }));
        }
        Ok(json!({ "data": {} }))
    }
}

fn make_issue(num: u64, title: &str) -> Value {
    json!({
        "number": num,
        "title": title,
        "body": format!("Body for issue #{num}"),
        "state": "open",
        "updated_at": "2026-12-01T00:00:00Z",
        "labels": [{ "name": "pdd:auto" }],
        "user": { "login": "alice" }
    })
}

fn ok_stage(payload: Value) -> Result<StageRunResult, String> {
    Ok(StageRunResult {
        ok: true,
        stage: "stage".to_string(),
        provider: "codex".to_string(),
        read_only: false,
        exit_code: Some(0),
        exit_signal: None,
        timed_out: false,
        stalled: false,
        aborted: false,
        output_limit_exceeded: false,
        cap_exceeded: None,
        duration_ms: 5,
        parsed: None,
        text: payload.to_string(),
        json: Some(payload),
        stdout: String::new(),
        stderr: String::new(),
        error: None,
        failure: None,
        skipped_credit_count: 0,
    })
}

#[test]
fn headroom_pressure_quota_backoff_and_file_conflict_unit_invariants() {
    let limits = ResourceLimits {
        profile: "vm".to_string(),
        max_parallel: 6,
        min_free_ram_gb: 4.0,
        min_free_disk_gb: 15.0,
        max_cpu_load: Some(8.0),
        quota_backoff_ms: 60_000,
    };
    let gib = 1024.0 * 1024.0 * 1024.0;
    let healthy = MachineObservation {
        free_ram_bytes: Some(32.0 * gib),
        free_disk_bytes: Some(100.0 * gib),
        cpu_load: Some(1.5),
        cpu_count: Some(8),
        pressure_level: Some(0),
    };
    let hr_ok = evaluate_machine_headroom_with_obs(&healthy, &limits, 0, 0, 10_000, vec![]);
    assert!(hr_ok.can_spawn);
    assert_eq!(hr_ok.effective_limit, 6);

    // macOS critical memory pressure level >= 2 caps spawn
    let mut high_pressure = healthy.clone();
    high_pressure.pressure_level = Some(2);
    let hr_p = evaluate_machine_headroom_with_obs(&high_pressure, &limits, 0, 0, 10_000, vec![]);
    assert!(!hr_p.can_spawn);
    assert!(hr_p
        .reasons
        .iter()
        .any(|r| r.contains("OS memory pressure level 2")));

    // Active quota backoff caps effective_limit to 1
    let hr_qb = evaluate_machine_headroom_with_obs(&healthy, &limits, 0, 55_000, 10_000, vec![]);
    assert!(hr_qb.can_spawn);
    assert_eq!(hr_qb.effective_limit, 1);
    assert!(hr_qb
        .reasons
        .iter()
        .any(|r| r.contains("quota backoff (45s remaining)")));

    // File conflict: prompt-vs-code stem overlap + solo unknown-scope deferral
    let active = vec![WorkerScope {
        issue: Some(11),
        touched_files: vec!["prompts/auth/login.prompt.md".to_string()],
        worktree_path: None,
    }];
    let stem_hit = has_file_conflict(&["src/auth/login.rs".to_string()], &active);
    assert!(stem_hit.conflict);
    assert_eq!(stem_hit.reason.as_deref(), Some("overlapping-files"));
    assert_eq!(stem_hit.conflicting_issue, Some(11));

    let unknown_hit = has_file_conflict(&[], &active);
    assert!(unknown_hit.conflict);
    assert_eq!(
        unknown_hit.reason.as_deref(),
        Some("unknown-scope-while-active")
    );

    let disjoint = has_file_conflict(&["src/billing/invoice.rs".to_string()], &active);
    assert!(!disjoint.conflict);
}

#[test]
fn tick_low_ram_throttles_and_low_disk_prunes_stale_worktree_while_status_is_readonly() {
    let (tmp, repo) = init_test_repo(5, 2);
    let state_root = tmp.path().join("state");
    fs::create_dir_all(&state_root).unwrap();
    let wt_root = default_worktree_root_for(&state_root, &repo);
    fs::create_dir_all(&wt_root).unwrap();

    // Create a real stale git worktree + a real active git worktree + a symlink decoy inside wt_root
    let stale_wt = wt_root.join("issue-999");
    let active_wt = wt_root.join("issue-888");
    let decoy_target = tmp.path().join("outside-target");
    fs::create_dir_all(&decoy_target).unwrap();
    let decoy_link = wt_root.join("issue-symlink");
    run_git(
        &repo,
        &[
            "worktree",
            "add",
            "--detach",
            stale_wt.to_str().unwrap(),
            "HEAD",
        ],
    );
    run_git(
        &repo,
        &[
            "worktree",
            "add",
            "--detach",
            active_wt.to_str().unwrap(),
            "HEAD",
        ],
    );
    #[cfg(unix)]
    std::os::unix::fs::symlink(&decoy_target, &decoy_link).unwrap();

    // Register active worker #888 with our own live PID so it is preserved during pruning
    register_active_worker(
        &state_root,
        "org/repo",
        ActiveWorkerRecord {
            job_id: None,
            issue: 888,
            pid: std::process::id(),
            worktree_path: active_wt.to_string_lossy().into_owned(),
            started_at: "1700000000000".to_string(),
            touched_files: vec!["src/other.rs".to_string()],
        },
    );

    let mut env = BTreeMap::new();
    env.insert(
        "HOME".into(),
        repo.parent().unwrap().to_string_lossy().into_owned(),
    );
    env.insert(
        "PATH".to_string(),
        std::env::var("PATH").unwrap_or_default(),
    );
    let gh = ParallelGh::new(vec![make_issue(10, "Fix widget")]);
    let runner: Box<StageRunnerFn<'_>> = Box::new(|stage, _pb, _cwd, _prov, _ro, _payload| {
        if stage == "classify" {
            ok_stage(json!({ "class": "ready", "mode": "bug", "touched_files": ["src/widget.rs"] }))
        } else {
            panic!("should not run stage {stage} when throttled")
        }
    });

    // 1. Read-only `autopilot status` MUST NOT prune the stale worktree AND must show active worker #888!
    let mut status_flags = BTreeMap::new();
    status_flags.insert("json".to_string(), AutopilotFlag::Bool(true));
    let status_reply = run_autopilot_command(&AutopilotCommandInput {
        subcommand: "status",
        args: &[],
        flags: &status_flags,
        cwd: &repo,
        env: &env,
        state_root: Some(&state_root),
        base_ref: Some("main"),
        now_override_ms: Some(1_700_000_000_000),
        gh: Some(&gh),
        stage_runner: Some(runner.as_ref()),
        pdd_bin: None,
        available_providers: Some(&["codex".to_string(), "claude".to_string()]),
        skip_live_health: true,
    });
    assert_eq!(
        status_reply.exit_code, 0,
        "status stderr: {}",
        status_reply.stderr
    );
    assert!(
        stale_wt.exists(),
        "read-only status must NEVER prune stale worktree!"
    );
    let cap_workers = status_reply.json.as_ref().unwrap()["capacity"]["activeWorkers"]
        .as_array()
        .unwrap();
    assert_eq!(cap_workers.len(), 1);
    assert_eq!(cap_workers[0]["issue"].as_u64(), Some(888));

    // 2. Low-disk `tick` (--min-free-disk-gb 999999) prunes stale worktree #999, keeps active #888 & symlink decoy, and throttles!
    let mut disk_flags = BTreeMap::new();
    disk_flags.insert("json".to_string(), AutopilotFlag::Bool(true));
    disk_flags.insert(
        "concurrency".to_string(),
        AutopilotFlag::Text("1".to_string()),
    );
    disk_flags.insert(
        "min-free-disk-gb".to_string(),
        AutopilotFlag::Text("4095".to_string()),
    );
    let disk_reply = run_autopilot_command(&AutopilotCommandInput {
        subcommand: "tick",
        args: &[],
        flags: &disk_flags,
        cwd: &repo,
        env: &env,
        state_root: Some(&state_root),
        base_ref: Some("main"),
        now_override_ms: Some(1_700_000_000_000),
        gh: Some(&gh),
        stage_runner: Some(runner.as_ref()),
        pdd_bin: None,
        available_providers: Some(&["codex".to_string(), "claude".to_string()]),
        skip_live_health: true,
    });
    assert_eq!(
        disk_reply.exit_code, 0,
        "disk tick err: {}",
        disk_reply.stderr
    );
    let dj = disk_reply.json.as_ref().unwrap();
    assert_eq!(dj["status"].as_str(), Some("throttled"), "dj={dj}");
    assert!(
        !stale_wt.exists(),
        "stale worktree #999 must have been pruned!"
    );
    assert!(
        active_wt.exists(),
        "active registered worktree #888 must be preserved!"
    );
    assert!(
        decoy_target.exists(),
        "symlink decoy target must NEVER be removed!"
    );
    let pruned = dj["prunedWorktrees"].as_array().unwrap();
    assert_eq!(
        pruned.len(),
        1,
        "expected 1 pruned worktree, got {pruned:?}"
    );
    assert!(
        gh.mutations.lock().unwrap().is_empty(),
        "throttled tick must make 0 GitHub mutations"
    );

    // 3. Low-RAM `tick` (--min-free-ram-gb 999999) throttles cleanly with free RAM reason!
    let mut ram_flags = BTreeMap::new();
    ram_flags.insert("json".to_string(), AutopilotFlag::Bool(true));
    ram_flags.insert(
        "concurrency".to_string(),
        AutopilotFlag::Text("1".to_string()),
    );
    ram_flags.insert(
        "min-free-ram-gb".to_string(),
        AutopilotFlag::Text("512".to_string()),
    );
    let ram_reply = run_autopilot_command(&AutopilotCommandInput {
        subcommand: "tick",
        args: &[],
        flags: &ram_flags,
        cwd: &repo,
        env: &env,
        state_root: Some(&state_root),
        base_ref: Some("main"),
        now_override_ms: Some(1_700_000_000_000),
        gh: Some(&gh),
        stage_runner: Some(runner.as_ref()),
        pdd_bin: None,
        available_providers: Some(&["codex".to_string(), "claude".to_string()]),
        skip_live_health: true,
    });
    assert_eq!(ram_reply.exit_code, 0);
    let rj = ram_reply.json.as_ref().unwrap();
    assert_eq!(rj["status"].as_str(), Some("throttled"));
    assert!(
        rj["reasons"]
            .as_array()
            .unwrap()
            .iter()
            .any(|r| r.as_str().unwrap_or("").contains("capped by free RAM")),
        "expected free RAM reason in {rj}"
    );
}

#[test]
fn tick_batch_triages_past_out_of_scope_and_tracks_active_worker_lifecycle() {
    let (tmp, repo) = init_test_repo(5, 1);
    let state_root = tmp.path().join("state");
    fs::create_dir_all(&state_root).unwrap();
    let mut env = BTreeMap::new();
    env.insert(
        "HOME".into(),
        repo.parent().unwrap().to_string_lossy().into_owned(),
    );
    env.insert(
        "PATH".to_string(),
        std::env::var("PATH").unwrap_or_default(),
    );

    // Queue: #21 out-of-scope, #22 needs-person, #23 ready
    let gh = ParallelGh::new(vec![
        make_issue(21, "Off-topic question"),
        make_issue(22, "Ambiguous request"),
        make_issue(23, "Fix parser bug"),
    ]);
    let saw_active_during_solve = Arc::new(AtomicUsize::new(0));
    let saw_clone = Arc::clone(&saw_active_during_solve);
    let sr_clone = state_root.clone();

    let runner: Box<StageRunnerFn<'_>> = Box::new(move |stage, _pb, cwd, _prov, _ro, payload| {
        let num = payload["issue"]["number"].as_u64().unwrap_or(0);
        match stage {
            "classify" => match num {
                21 => ok_stage(
                    json!({ "class": "out-of-scope", "mode": "bug", "reason": "not a repo issue" }),
                ),
                22 => ok_stage(
                    json!({ "class": "needs-person", "mode": "bug", "question": "Which API?" }),
                ),
                23 => ok_stage(
                    json!({ "class": "ready", "mode": "bug", "touched_files": ["src/parser.rs"] }),
                ),
                _ => panic!("unexpected issue {num}"),
            },
            "solve" => {
                // Verify active worker #23 IS registered on disk right now!
                let active = read_active_workers(&sr_clone, "org/repo");
                if active
                    .iter()
                    .any(|w| w.issue == 23 && !w.worktree_path.is_empty())
                {
                    saw_clone.fetch_add(1, Ordering::SeqCst);
                }
                fs::write(cwd.join("fix23.txt"), "fixed\n").unwrap();
                run_git(cwd, &["add", "fix23.txt"]);
                run_git(cwd, &["commit", "-m", "fix #23"]);
                ok_stage(json!({ "summary": "Fixed parser bug" }))
            }
            "break-it" => ok_stage(json!({ "verdict": "PASS", "findings": [] })),
            "review" => ok_stage(json!({ "verdict": "PASS", "must_fix": [] })),
            other => panic!("unexpected stage {other}"),
        }
    });

    let mut flags = BTreeMap::new();
    flags.insert("json".to_string(), AutopilotFlag::Bool(true));
    flags.insert(
        "concurrency".to_string(),
        AutopilotFlag::Text("1".to_string()),
    );
    let reply = run_autopilot_command(&AutopilotCommandInput {
        subcommand: "tick",
        args: &[],
        flags: &flags,
        cwd: &repo,
        env: &env,
        state_root: Some(&state_root),
        base_ref: Some("main"),
        now_override_ms: Some(1_700_000_000_000),
        gh: Some(&gh),
        stage_runner: Some(runner.as_ref()),
        pdd_bin: None,
        available_providers: Some(&["codex".to_string(), "claude".to_string()]),
        skip_live_health: true,
    });
    assert_eq!(
        reply.exit_code, 0,
        "stderr: {} stdout: {}",
        reply.stderr, reply.stdout
    );
    let j = reply.json.as_ref().unwrap();
    // Tick MUST have skipped past #21 (out-of-scope) and #22 (needs-person) and solved #23!
    assert_eq!(
        j["issue"].as_u64(),
        Some(23),
        "expected tick to continue past out-of-scope to #23: {j}"
    );
    assert!(
        j["pr"]["number"].as_u64().is_some(),
        "expected PR opened for #23: {j}"
    );
    // Verify #21 had 0 GitHub mutations (quiet skip)
    assert!(
        !gh.mutations
            .lock()
            .unwrap()
            .iter()
            .any(|(_, p)| p.contains("/issues/21")),
        "out-of-scope #21 must have 0 GitHub mutations!"
    );
    // Verify active worker was visible during solve AND unregistered after completion
    assert_eq!(
        saw_active_during_solve.load(Ordering::SeqCst),
        1,
        "active worker #23 must be registered during solve"
    );
    assert!(
        read_active_workers(&state_root, "org/repo").is_empty(),
        "active worker #23 must be unregistered after worktree cleanup"
    );

    // Bounded max_triage_per_tick=2 with 3 out-of-scope issues returns triaged-batch of size 2
    let (tmp2, repo2) = init_test_repo(2, 1);
    let sr2 = tmp2.path().join("state");
    fs::create_dir_all(&sr2).unwrap();
    let gh2 = ParallelGh::new(vec![
        make_issue(31, "Off 1"),
        make_issue(32, "Off 2"),
        make_issue(33, "Off 3"),
    ]);
    let runner2: Box<StageRunnerFn<'_>> = Box::new(|stage, _pb, _cwd, _prov, _ro, _payload| {
        assert_eq!(stage, "classify");
        ok_stage(json!({ "class": "out-of-scope", "mode": "bug", "reason": "noise" }))
    });
    let r2 = run_autopilot_command(&AutopilotCommandInput {
        subcommand: "tick",
        args: &[],
        flags: &flags,
        cwd: &repo2,
        env: &env,
        state_root: Some(&sr2),
        base_ref: Some("main"),
        now_override_ms: Some(1_700_000_000_000),
        gh: Some(&gh2),
        stage_runner: Some(runner2.as_ref()),
        pdd_bin: None,
        available_providers: Some(&["codex".to_string(), "claude".to_string()]),
        skip_live_health: true,
    });
    assert_eq!(r2.exit_code, 0);
    let j2 = r2.json.as_ref().unwrap();
    assert_eq!(j2["status"].as_str(), Some("triaged-batch"), "j2={j2}");
    assert_eq!(
        j2["triaged"].as_array().unwrap().len(),
        2,
        "must bound to max_triage_per_tick=2: {j2}"
    );
}

#[test]
fn tick_parallel_pool_runs_disjoint_issues_concurrently_and_defers_stem_and_unknown_conflicts() {
    let (tmp, repo) = init_test_repo(10, 3);
    let state_root = tmp.path().join("state");
    fs::create_dir_all(&state_root).unwrap();
    let mut env = BTreeMap::new();
    env.insert(
        "HOME".into(),
        repo.parent().unwrap().to_string_lossy().into_owned(),
    );
    env.insert(
        "PATH".to_string(),
        std::env::var("PATH").unwrap_or_default(),
    );

    // 4 ready issues:
    //  #11: prompts/billing.prompt.md  (runs concurrently!)
    //  #12: src/billing.rs             (stem conflict with #11 -> deferred!)
    //  #13: src/ui.rs                  (disjoint -> runs concurrently with #11!)
    //  #14: []                         (unknown scope while active -> deferred!)
    //  #15: out-of-scope               (quietly triaged alongside parallel batch!)
    let gh = ParallelGh::new(vec![
        make_issue(11, "Billing prompt"),
        make_issue(12, "Billing code"),
        make_issue(13, "UI tweak"),
        make_issue(14, "Unknown scope"),
        make_issue(15, "Out of scope"),
    ]);

    let in_flight = Arc::new(AtomicUsize::new(0));
    let peak_concurrent = Arc::new(AtomicUsize::new(0));

    let in_f = Arc::clone(&in_flight);
    let peak = Arc::clone(&peak_concurrent);

    let runner: Box<StageRunnerFn<'_>> = Box::new(move |stage, _pb, cwd, _prov, _ro, payload| {
        let num = payload["issue"]["number"].as_u64().unwrap_or(0);
        match stage {
            "classify" => match num {
                11 => ok_stage(
                    json!({ "class": "ready", "mode": "bug", "touched_files": ["prompts/billing.prompt.md"] }),
                ),
                12 => ok_stage(
                    json!({ "class": "ready", "mode": "bug", "touched_files": ["src/billing.rs"] }),
                ),
                13 => ok_stage(
                    json!({ "class": "ready", "mode": "bug", "touched_files": ["src/ui.rs"] }),
                ),
                14 => ok_stage(json!({ "class": "ready", "mode": "bug", "touched_files": [] })),
                15 => {
                    ok_stage(json!({ "class": "out-of-scope", "mode": "bug", "reason": "ignored" }))
                }
                _ => panic!("unexpected issue {num}"),
            },
            "solve" => {
                // Barrier proves #11 and #13 execute genuinely concurrently in separate OS threads & worktrees!
                let cur = in_f.fetch_add(1, Ordering::SeqCst) + 1;
                peak.fetch_max(cur, Ordering::SeqCst);
                std::thread::sleep(Duration::from_millis(150));
                let fname = format!("fix_{num}.txt");
                fs::write(cwd.join(&fname), format!("fix {num}\n")).unwrap();
                run_git(cwd, &["add", &fname]);
                run_git(cwd, &["commit", "-m", &format!("fix #{num}")]);
                in_f.fetch_sub(1, Ordering::SeqCst);
                ok_stage(json!({ "summary": format!("Fixed #{num}") }))
            }
            "break-it" => ok_stage(json!({ "verdict": "PASS", "findings": [] })),
            "review" => ok_stage(json!({ "verdict": "PASS", "must_fix": [] })),
            other => panic!("unexpected stage {other}"),
        }
    });

    let mut flags = BTreeMap::new();
    flags.insert("json".to_string(), AutopilotFlag::Bool(true));
    flags.insert(
        "concurrency".to_string(),
        AutopilotFlag::Text("3".to_string()),
    );
    let reply = run_autopilot_command(&AutopilotCommandInput {
        subcommand: "tick",
        args: &[],
        flags: &flags,
        cwd: &repo,
        env: &env,
        state_root: Some(&state_root),
        base_ref: Some("main"),
        now_override_ms: Some(1_700_000_000_000),
        gh: Some(&gh),
        stage_runner: Some(runner.as_ref()),
        pdd_bin: None,
        available_providers: Some(&["codex".to_string(), "claude".to_string()]),
        skip_live_health: true,
    });
    assert_eq!(
        reply.exit_code, 0,
        "stderr: {} stdout: {}",
        reply.stderr, reply.stdout
    );
    let j = reply.json.as_ref().unwrap();
    assert_eq!(j["parallel"].as_bool(), Some(true), "j={j}");
    assert_eq!(j["status"].as_str(), Some("parallel-batch"), "j={j}");
    assert!(
        peak_concurrent.load(Ordering::SeqCst) >= 2,
        "expected >= 2 simultaneous workers, got {}",
        peak_concurrent.load(Ordering::SeqCst)
    );

    // #12 (stem overlap with #11) and #14 (unknown scope) MUST be deferred!
    let deferred = j["deferred"].as_array().unwrap();
    let def_issues: Vec<u64> = deferred
        .iter()
        .filter_map(|d| d["issue"].as_u64())
        .collect();
    assert!(
        def_issues.contains(&12),
        "expected stem-conflicting #12 deferred: {deferred:?}"
    );
    assert!(
        def_issues.contains(&14),
        "expected unknown-scope #14 deferred: {deferred:?}"
    );

    // #15 (out-of-scope) triaged quietly + #11 and #13 completed with PRs!
    let triaged = j["triaged"].as_array().unwrap();
    assert!(triaged
        .iter()
        .any(|t| t["issue"].as_u64() == Some(15) && t["status"].as_str() == Some("out-of-scope")));
    let results = j["results"].as_array().unwrap();
    let solved_issues: Vec<u64> = results
        .iter()
        .filter(|r| r.get("pr").is_some())
        .filter_map(|r| r["issue"].as_u64())
        .collect();
    assert!(
        solved_issues.contains(&11) && solved_issues.contains(&13),
        "expected #11 and #13 PRs: {results:?}"
    );
    assert!(
        read_active_workers(&state_root, "org/repo").is_empty(),
        "all active workers must be unregistered after pool finishes"
    );
}

#[test]
fn tick_shepherd_throttles_on_low_ram_and_disk_before_claiming_pr() {
    let (_tmp, repo) = init_test_repo(5, 1);
    let state_root = _tmp.path().join("state");
    let mut env = BTreeMap::new();
    env.insert(
        "HOME".into(),
        repo.parent().unwrap().to_string_lossy().into_owned(),
    );
    env.insert(
        "PATH".to_string(),
        std::env::var("PATH").unwrap_or_default(),
    );
    let head_sha = "a1b2c3d4e5f6a1b2c3d4e5f6a1b2c3d4e5f6a1b2";

    let gh = ParallelGh::new(vec![]);
    gh.open_pulls.lock().unwrap().push(json!({
        "number": 77,
        "state": "open",
        "draft": false,
        "merged": false,
        "merged_at": null,
        "title": "Failing PR needing shepherd",
        "labels": [{"name": "pdd:auto"}],
        "head": {
            "ref": "autopilot/issue-77",
            "sha": head_sha,
            "repo": {"full_name": "org/repo"}
        },
        "base": {"ref": "main"},
        "mergeable": false,
        "mergeable_state": "dirty"
    }));

    let wt_root = default_worktree_root_for(&state_root, &repo);
    fs::create_dir_all(&wt_root).unwrap();
    let stale_wt = wt_root.join("issue-999");
    run_git(
        &repo,
        &[
            "worktree",
            "add",
            "--detach",
            stale_wt.to_str().unwrap(),
            "HEAD",
        ],
    );

    let stage_calls = Arc::new(Mutex::new(0usize));
    let sc = Arc::clone(&stage_calls);
    let runner: Box<StageRunnerFn> = Box::new(move |_, _, _, _, _, _| {
        *sc.lock().unwrap() += 1;
        ok_stage(json!({"outcome": "landed"}))
    });

    // 1. Low RAM triggers shepherd throttle before claiming PR #77 (0 mutations, 0 stage runs).
    let mut ram_flags = BTreeMap::new();
    ram_flags.insert("json".to_string(), AutopilotFlag::Bool(true));
    ram_flags.insert(
        "min-free-ram-gb".to_string(),
        AutopilotFlag::Text("512".to_string()),
    );
    let rep_ram = run_autopilot_command(&AutopilotCommandInput {
        subcommand: "tick",
        args: &[],
        flags: &ram_flags,
        cwd: &repo,
        env: &env,
        state_root: Some(&state_root),
        base_ref: Some("main"),
        now_override_ms: Some(1_700_000_000_000),
        gh: Some(&gh),
        stage_runner: Some(runner.as_ref()),
        pdd_bin: None,
        available_providers: Some(&["codex".to_string(), "claude".to_string()]),
        skip_live_health: true,
    });
    assert_eq!(rep_ram.exit_code, 0, "stderr={}", rep_ram.stderr);
    let rj = rep_ram.json.as_ref().unwrap();
    assert_eq!(rj["status"].as_str(), Some("throttled"), "rj={rj}");
    assert_eq!(rj["stage"].as_str(), Some("land"), "rj={rj}");
    assert_eq!(rj["prNumber"].as_u64(), Some(77), "rj={rj}");
    assert_eq!(*stage_calls.lock().unwrap(), 0, "must not spawn LAND stage");
    assert!(
        gh.mutations.lock().unwrap().is_empty(),
        "must make 0 GitHub mutations when throttled"
    );

    // 2. Low disk triggers shepherd throttle AND prunes stale worktree!
    let mut disk_flags = BTreeMap::new();
    disk_flags.insert("json".to_string(), AutopilotFlag::Bool(true));
    disk_flags.insert(
        "min-free-disk-gb".to_string(),
        AutopilotFlag::Text("4095".to_string()),
    );
    let rep_disk = run_autopilot_command(&AutopilotCommandInput {
        subcommand: "tick",
        args: &[],
        flags: &disk_flags,
        cwd: &repo,
        env: &env,
        state_root: Some(&state_root),
        base_ref: Some("main"),
        now_override_ms: Some(1_700_000_010_000),
        gh: Some(&gh),
        stage_runner: Some(runner.as_ref()),
        pdd_bin: None,
        available_providers: Some(&["codex".to_string(), "claude".to_string()]),
        skip_live_health: true,
    });
    assert_eq!(rep_disk.exit_code, 0, "stderr={}", rep_disk.stderr);
    let dj = rep_disk.json.as_ref().unwrap();
    assert_eq!(dj["status"].as_str(), Some("throttled"), "dj={dj}");
    assert_eq!(dj["stage"].as_str(), Some("land"), "dj={dj}");
    assert!(
        !stale_wt.exists(),
        "stale worktree must be pruned on low disk"
    );
    assert!(
        gh.mutations.lock().unwrap().is_empty(),
        "must make 0 GitHub mutations when throttled"
    );
}
