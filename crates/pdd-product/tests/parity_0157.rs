//! Parity tests for 0.1.57 `pdd-product` features (PR #3788 / #3780 anti-hang):
//! - Bounded `gh` CLI timeouts (`DEFAULT_GH_TIMEOUT_MS`, shared `github_budget_ms`,
//!   `GH_PROMPT_DISABLED=1`, `GIT_TERMINAL_PROMPT=0`, exact timeout error wording).
//! - Single-pass saved Story evidence scanning with 4 KiB head-peek skipping hundreds
//!   of unrelated repository batches in sub-second wall time.
//! - Prefetch / single-pass saved-evidence memoization and `pdd autopilot tick --issue` handoff.

use pdd_product::cli::{run_product, ProductCommandInput};
use pdd_product::tracker::fast_saved_evidence::{
    peek_top_level_batch_root, read_saved_story_evidence_fast,
};
use pdd_product::tracker::github_state::{
    format_timeout_error, format_timeout_ms, BaseSourceView, IssueLookupByNumber, IssueSearchPage,
    NativeProductPorts, ProductIssueRecord, ProductPorts, ProductRepoInfo, SavedStoryEvidenceReply,
    SavedStoryEvidenceRow, DEFAULT_GH_TIMEOUT_MS, DEFAULT_GITHUB_BUDGET_MS, DEFAULT_GIT_TIMEOUT_MS,
    MAX_GITHUB_CONCURRENCY,
};
use pdd_product::tracker::pr_matching::{LocalRunRecord, PullRequestRecord};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;
use tempfile::tempdir;

#[test]
fn pr3788_bounded_gh_timeout_and_shared_github_budget_fail_fast() {
    assert_eq!(DEFAULT_GH_TIMEOUT_MS, 8_000);
    assert_eq!(DEFAULT_GIT_TIMEOUT_MS, 10_000);
    assert_eq!(DEFAULT_GITHUB_BUDGET_MS, 10_000);
    assert_eq!(MAX_GITHUB_CONCURRENCY, 6);
    assert_eq!(format_timeout_ms(8_000), "8s");
    assert_eq!(format_timeout_ms(1_500), "1.5s");
    assert_eq!(format_timeout_ms(250), "250ms");
    assert!(format_timeout_error("gh", &["api", "user"], 8_000, false)
        .contains("Timed out running gh api user (after 8s)"));
    assert!(format_timeout_error("gh", &["pr", "view"], 10_000, true)
        .contains("GitHub time budget (10s) exceeded"));

    // Create a fake slow `gh` executable that sleeps 10s (and checks GH_PROMPT_DISABLED=1).
    let tmp = tempdir().unwrap();
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&bin_dir).unwrap();
    let fake_gh = bin_dir.join("gh");
    fs::write(
        &fake_gh,
        "#!/bin/sh\nif [ \"$GH_PROMPT_DISABLED\" != \"1\" ]; then echo missing-prompt-disabled >&2; exit 2; fi\nsleep 10\n",
    )
    .unwrap();
    let mut perms = fs::metadata(&fake_gh).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&fake_gh, perms).unwrap();

    let mut env = BTreeMap::new();
    let base_path = std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string());
    env.insert(
        "PATH".to_string(),
        format!("{}:{base_path}", bin_dir.display()),
    );

    let ports = NativeProductPorts::new(env)
        .with_command_timeout_ms(120)
        .with_github_budget_ms(150);

    let started = Instant::now();
    let err1 = ports
        .issue_by_number(tmp.path(), "owner/repo", 42)
        .expect_err("slow gh must time out");
    let elapsed1 = started.elapsed();
    assert!(
        err1.contains("Timed out running gh api") && err1.contains("gh auth status"),
        "unexpected timeout error: {err1}"
    );
    assert!(
        elapsed1.as_millis() < 2000,
        "bounded gh timeout took too long: {elapsed1:?}"
    );

    // Wait past the 150ms shared GitHub budget; next gh call must trip budget immediately (<50ms)!
    std::thread::sleep(std::time::Duration::from_millis(60));
    let started2 = Instant::now();
    let err2 = ports
        .current_actor(tmp.path())
        .expect_err("shared budget must fail immediately");
    assert!(
        err2.contains("GitHub time budget"),
        "expected budget error, got: {err2}"
    );
    assert!(
        started2.elapsed().as_millis() < 100,
        "budget fail-fast should not spawn gh"
    );
}

#[test]
fn pr3788_fast_saved_evidence_single_pass_head_peek_is_sub_second() {
    let tmp = tempdir().unwrap();
    let project_root = tmp.path().join("my-project");
    let other_root = tmp.path().join("other-project");
    let state_dir = tmp.path().join("state");
    let batches_dir = state_dir.join("batches");
    fs::create_dir_all(&project_root).unwrap();
    fs::create_dir_all(&other_root).unwrap();
    fs::create_dir_all(&batches_dir).unwrap();

    // Test peek_top_level_batch_root directly.
    let sample_head = r#"{"version":1,"batch":"b-001","root":"/tmp/demo","rows":[{"story":"x"}]}"#;
    assert_eq!(
        peek_top_level_batch_root(sample_head, "b-001").as_deref(),
        Some("/tmp/demo")
    );
    assert_eq!(peek_top_level_batch_root(sample_head, "wrong-name"), None);

    // Populate 200 unrelated batches with big payloads (skipped via 4 KiB head peek!)
    let big_pad = "x".repeat(16_384);
    for i in 0..200 {
        let name = format!("batch-other-{i:04}");
        let dir = batches_dir.join(&name);
        fs::create_dir_all(&dir).unwrap();
        let doc = json!({
            "version": 1,
            "batch": name,
            "root": other_root.to_string_lossy(),
            "intent": "check",
            "padding": big_pad,
            "rows": [{"story": "user_stories/S99.md", "test": "test/s99.json", "request_ids": ["r1"], "pass": true}]
        });
        fs::write(dir.join("batch.json"), doc.to_string()).unwrap();
    }

    // Add 1 diagnostic batch (must be skipped) and 1 real matching batch for my-project.
    let diag_dir = batches_dir.join("batch-diag");
    fs::create_dir_all(&diag_dir).unwrap();
    fs::write(
        diag_dir.join("batch.json"),
        json!({
            "version": 1,
            "batch": "batch-diag",
            "root": project_root.to_string_lossy(),
            "diagnostic": true,
            "intent": "check",
            "rows": [{"story": "user_stories/S01-diag.md", "test": "test/s01.json", "request_ids": ["r1"], "pass": true}]
        })
        .to_string(),
    )
    .unwrap();

    let real_dir = batches_dir.join("batch-real-01");
    fs::create_dir_all(&real_dir).unwrap();
    fs::write(
        real_dir.join("batch.json"),
        json!({
            "version": 1,
            "batch": "batch-real-01",
            "root": project_root.to_string_lossy(),
            "intent": "check",
            "finished_at": 1_700_000_000_000i64,
            "rows": [
                {"story": "user_stories/S01-login.md", "test": "test/s01.json", "request_ids": ["req-1"], "pass": true, "result": "✓"}
            ]
        })
        .to_string(),
    )
    .unwrap();

    let mut env = BTreeMap::new();
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state_dir.to_string_lossy().into_owned(),
    );

    let started = Instant::now();
    let reply = read_saved_story_evidence_fast(&project_root, Some(&project_root), &env);
    let elapsed = started.elapsed();

    assert_eq!(reply.stories.len(), 1);
    assert_eq!(reply.stories[0].story, "user_stories/S01-login.md");
    assert!(reply.stories[0].pass && reply.stories[0].current);
    assert!(
        elapsed.as_millis() < 1000,
        "single-pass head-peek scan must be sub-second, took {elapsed:?}"
    );
}

struct CountingMockPorts {
    saved_calls: AtomicUsize,
    map_md: String,
    plan_md: String,
}

impl ProductPorts for CountingMockPorts {
    fn uses_custom_reader(&self) -> bool {
        true
    }
    fn read_file(&self, path: &Path) -> Result<String, String> {
        let s = path.to_string_lossy();
        if s.ends_with("product/map.md") {
            return Ok(self.map_md.clone());
        }
        if s.ends_with("product/plan.md") {
            return Ok(self.plan_md.clone());
        }
        Err(format!("ENOENT: {s}"))
    }
    fn list_runs(&self, _cwd: &Path) -> Result<Vec<LocalRunRecord>, String> {
        Ok(vec![])
    }
    fn resolve_repository(&self, _cwd: &Path) -> Result<ProductRepoInfo, String> {
        Ok(ProductRepoInfo {
            repository: "owner/demo".to_string(),
            default_branch: "main".to_string(),
        })
    }
    fn resolve_base_sha(&self, _cwd: &Path, _base: &str) -> Result<Option<String>, String> {
        Ok(Some("1234567890abcdef1234567890abcdef12345678".to_string()))
    }
    fn plan_on_base(&self, _cwd: &Path, _base: &str) -> Result<bool, String> {
        Ok(true)
    }
    fn issue_page(
        &self,
        _cwd: &Path,
        _repo: &str,
        _marker: &str,
        _page: usize,
        _per_page: usize,
    ) -> Result<IssueSearchPage, String> {
        Ok(IssueSearchPage {
            items: vec![],
            total_count: 0,
            incomplete_results: false,
        })
    }
    fn timeline_page(
        &self,
        _cwd: &Path,
        _repo: &str,
        _issue: u64,
        _page: usize,
        _per_page: usize,
    ) -> Result<Vec<Value>, String> {
        Ok(vec![])
    }
    fn pull_request(
        &self,
        _cwd: &Path,
        _repo: &str,
        number: u64,
    ) -> Result<PullRequestRecord, String> {
        Err(format!("unexpected PR #{number}"))
    }
    fn issue_by_number(
        &self,
        _cwd: &Path,
        _repo: &str,
        number: u64,
    ) -> Result<IssueLookupByNumber, String> {
        Ok(IssueLookupByNumber::Found(ProductIssueRecord {
            number,
            body: "<!-- pdd-product: run=r1 -->".to_string(),
            state: Some("OPEN".to_string()),
            author_login: Some("owner".to_string()),
            author_association: Some("OWNER".to_string()),
            created_at: Some("2026-11-30T00:00:00Z".to_string()),
            repository_url: Some("https://api.github.com/repos/owner/demo".to_string()),
            is_pull_request: false,
        }))
    }
    fn current_actor(&self, _cwd: &Path) -> Result<Option<String>, String> {
        Ok(Some("owner".to_string()))
    }
    fn create_issue(
        &self,
        _cwd: &Path,
        _repo: &str,
        _title: &str,
        _body: &str,
    ) -> Result<String, String> {
        Ok("https://github.com/owner/demo/issues/77".to_string())
    }
    fn reopen_issue(&self, _cwd: &Path, _repo: &str, _number: u64) -> Result<(), String> {
        Ok(())
    }
    fn read_product_state(&self, _cwd: &Path, _repo: &str) -> Result<Option<String>, String> {
        Ok(None)
    }
    fn write_product_state(&self, _cwd: &Path, _repo: &str, _json: &str) -> Result<(), String> {
        Ok(())
    }
    fn lock_product_state(&self, _cwd: &Path, _repo: &str) -> Result<String, String> {
        Ok("lock-1".to_string())
    }
    fn unlock_product_state(&self, _handle: &str) -> Result<(), String> {
        Ok(())
    }
    fn open_base_source(&self, cwd: &Path, _base: &str) -> Result<BaseSourceView, String> {
        Ok(BaseSourceView {
            root: Some(cwd.to_path_buf()),
            handle: None,
        })
    }
    fn close_base_source(&self, _handle: &str) -> Result<(), String> {
        Ok(())
    }
    fn saved_story_evidence(
        &self,
        _root: &Path,
        _comp: Option<&Path>,
    ) -> Result<SavedStoryEvidenceReply, String> {
        self.saved_calls.fetch_add(1, Ordering::SeqCst);
        Ok(SavedStoryEvidenceReply {
            stories: vec![SavedStoryEvidenceRow {
                story: "user_stories/S01-demo.md".to_string(),
                pass: true,
                current: true,
                remote: false,
                result: "✓".to_string(),
                at: 1000,
            }],
            warnings: vec![],
        })
    }
}

#[test]
fn pr3788_product_status_memoizes_saved_evidence_and_start_uses_autopilot_tick() {
    let tmp = tempdir().unwrap();
    let map_md = "# Demo Product: map\nSentence: \"A demo product.\"\nSize: medium (2 CORE Stories, 1 part)\n\n## Parts\n| Part | Folder | What it is |\n|---|---|---|\n| api | user_stories/api | Backend API. |\n\n## Stories\n| Id | Tag | Part | Slice | Story |\n|---|---|---|---|---|\n| S01 | CORE | api | 1 | First story |\n| S02 | CORE | api | 2 | Second story |\n";
    let plan_md = "# Demo Product: plan\n\n## Runs\n| Run | Part | Slice | Stories | Needs |\n|---|---|---|---|---|\n| r1 | api | 1 | S01 | - |\n| r2 | api | 2 | S02 | - |\n";
    let ports = CountingMockPorts {
        saved_calls: AtomicUsize::new(0),
        map_md: map_md.to_string(),
        plan_md: plan_md.to_string(),
    };

    let status_res = run_product(
        &ProductCommandInput {
            command: "status",
            run: None,
            no_run: false,
            agent: "codex",
            through: None,
            base: None,
            json: true,
            cwd: tmp.path(),
        },
        &ports,
    );
    assert_eq!(status_res.exit_code, 0, "msg={}", status_res.message);
    // Two planned runs sharing the same (cwd, base_view) MUST only scan saved evidence ONCE!
    assert_eq!(ports.saved_calls.load(Ordering::SeqCst), 1);

    let start_res = run_product(
        &ProductCommandInput {
            command: "start",
            run: Some("r1"),
            no_run: false,
            agent: "codex",
            through: None,
            base: None,
            json: false,
            cwd: tmp.path(),
        },
        &ports,
    );
    assert_eq!(start_res.exit_code, 0, "msg={}", start_res.message);
    assert!(
        start_res.message.contains("pdd autopilot tick --issue 77"),
        "expected 0.1.57 autopilot tick handoff, got: {}",
        start_res.message
    );
}
