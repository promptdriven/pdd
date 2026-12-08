//! Rust ports of the JS product tests (`test/product*.test.mjs`) that guard
//! user-visible `pdd product status|next|start` behavior: issue creation and
//! reuse, issue trust, the product state cache, remote PR progress, saved
//! checks, closed-unbuilt recovery, plan documents and audits.
//!
//! GitHub is never called. A fake `ProductPorts` stands in for `gh`; the
//! native state store and Git are real where a test needs them.
//! Part 2 of the tests ported from JS; shared helpers are repeated in each part.
#![allow(dead_code, unused_imports)]

use pdd_product::cli::{
    product_next, product_start, product_status, run_product, ProductCommandInput,
    ProductCommandResult,
};
use pdd_product::documents::{parse_product_documents, parse_product_world_writers};
use pdd_product::tracker::github_state::{
    BaseSourceView, IssueLookupByNumber, IssueSearchPage, NativeProductPorts, ProductIssueRecord,
    ProductPorts, ProductRepoInfo, SavedStoryEvidenceReply, SavedStoryEvidenceRow, StartRunReply,
    StartRunRequest,
};
use pdd_product::tracker::pr_matching::{LocalRunRecord, LocalSavedPr, PullRequestRecord};
use pdd_product::tracker::{read_product, source_fingerprint};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::cell::{RefCell, RefMut};
use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::TempDir;

// ---------- fixtures ----------

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn copy_dir(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).unwrap();
    for entry in fs::read_dir(src).unwrap() {
        let entry = entry.unwrap();
        let to = dst.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_dir(&entry.path(), &to);
        } else {
            fs::copy(entry.path(), &to).unwrap();
        }
    }
}

/// A fresh copy of `test/fixtures/coffee-pickup` (3 parts, 12 CORE Stories, 4 runs).
fn coffee() -> (TempDir, PathBuf) {
    let tmp = tempfile::tempdir().unwrap();
    let cwd = fs::canonicalize(tmp.path()).unwrap().join("repo");
    copy_dir(&repo_root().join("test/fixtures/coffee-pickup"), &cwd);
    (tmp, cwd)
}

fn scenario_file(name: &str, path: &str) -> String {
    let raw = fs::read_to_string(repo_root().join("test/runtime").join(name)).unwrap();
    let doc: Value = serde_json::from_str(&raw).unwrap();
    doc["initial_world"]["files"][path]["content"]
        .as_str()
        .unwrap()
        .to_string()
}

fn tips_map() -> String {
    scenario_file("product-map.json", "/project/product/map.md")
}

fn edit(path: &Path, from: &str, to: &str) {
    let text = fs::read_to_string(path).unwrap();
    assert!(text.contains(from), "{} lacks {from:?}", path.display());
    fs::write(path, text.replacen(from, to, 1)).unwrap();
}

fn git(cwd: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .args([
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.invalid",
        ])
        .args(args)
        .current_dir(cwd)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn git_commit_all(cwd: &Path, branch: &str) {
    git(cwd, &["init", "-q", "-b", branch]);
    git(cwd, &["add", "-A"]);
    git(cwd, &["commit", "-qm", "base"]);
}

fn marker(run: &str) -> String {
    format!("<!-- pdd-product: run={run} -->")
}

fn merge(mut base: Value, extra: Value) -> Value {
    if let (Some(b), Some(e)) = (base.as_object_mut(), extra.as_object()) {
        for (k, v) in e {
            b.insert(k.clone(), v.clone());
        }
    }
    base
}

fn issue(run: &str, number: u64) -> Value {
    json!({ "number": number, "body": marker(run), "state": "OPEN", "user": { "login": "maintainer" },
        "author_association": "MEMBER", "created_at": "2026-10-01T00:00:00Z" })
}

fn outsider(v: Value) -> Value {
    merge(
        v,
        json!({ "author_association": "NONE", "user": { "login": "outsider" } }),
    )
}

fn pr(number: u64, state: &str, body: &str) -> Value {
    json!({ "number": number, "url": format!("https://github.com/example/coffee/pull/{number}"), "body": body,
        "state": state, "isDraft": false, "updatedAt": "2026-10-02T00:00:00Z", "headRefName": format!("topic-{number}"),
        "isCrossRepository": false, "headRepository": { "name": "coffee" }, "headRepositoryOwner": { "login": "example" } })
}

fn code_pr(run: &str, number: u64) -> Value {
    pr(
        number,
        "MERGED",
        &format!("{}\n<!-- pdd-workflow:run-{number}:code -->", marker(run)),
    )
}

fn xref(number: u64) -> Value {
    json!({ "event": "cross-referenced", "source": { "issue": { "pull_request": {
        "html_url": format!("https://github.com/example/coffee/pull/{number}") } } } })
}

fn local(v: Value) -> LocalRunRecord {
    let s = |k: &str| v.get(k).and_then(Value::as_str).map(str::to_string);
    let prs = v["pr"]
        .as_array()
        .map(|a| {
            a.iter()
                .map(|p| LocalSavedPr {
                    number: p["number"].as_u64().unwrap(),
                    stage: p["stage"].as_str().map(str::to_string),
                    branch: p["branch"].as_str().map(str::to_string),
                })
                .collect()
        })
        .unwrap_or_default();
    LocalRunRecord {
        number: v["number"].as_u64().unwrap(),
        workflow: s("workflow"),
        product_marker: s("productMarker"),
        state: s("state").unwrap_or_else(|| "unknown".to_string()),
        stage_id: v["stage"]["id"].as_str().map(str::to_string),
        branch: s("branch"),
        base_branch: s("baseBranch"),
        root: s("root"),
        prs,
        raw_json: v,
    }
}

fn saved_row(story: &str, pass: bool, current: bool, at: i64) -> SavedStoryEvidenceRow {
    SavedStoryEvidenceRow {
        story: story.to_string(),
        pass,
        current,
        remote: false,
        result: if pass { "✓" } else { "no verdict" }.to_string(),
        at,
    }
}

// ---------- fake ports ----------

type IssueHook = Box<dyn Fn(u64, &mut World) -> Option<Result<IssueLookupByNumber, String>>>;
type WorldHook = Box<dyn Fn(&mut World)>;
type WriteHook = Box<dyn Fn(&str, &Path)>;
type SavedHook = Box<dyn Fn(&Path, Option<&Path>) -> Vec<SavedStoryEvidenceRow>>;

struct World {
    repo: String,
    default_branch: String,
    issues: Vec<Value>,
    indexed: Option<Vec<Value>>,
    runs: Vec<LocalRunRecord>,
    prs: Vec<Value>,
    events: HashMap<u64, Vec<Value>>,
    state: Option<String>,
    clock: i64,
    actor: Result<Option<String>, String>,
    plan_on_base: bool,
    base_sha: Option<String>,
    saved: Vec<SavedStoryEvidenceRow>,
    saved_by_comparison: Option<SavedHook>,
    saved_err: Option<String>,
    with_start: bool,
    reopen_opens: bool,
    next_number: u64,
    fail: bool,
    fail_write_at: Option<usize>,
    create_reply: Option<Result<String, String>>,
    search_reply: Option<IssueSearchPage>,
    issue_hook: Option<IssueHook>,
    search_hook: Option<WorldHook>,
    create_hook: Option<WorldHook>,
    write_hook: Option<WriteHook>,
    view: Option<BaseSourceView>,
    files: Option<HashMap<String, String>>,
    env: BTreeMap<String, String>,
    // observations
    gh: usize,
    repo_calls: usize,
    searches: Vec<(String, usize, usize)>,
    direct: Vec<u64>,
    creates: Vec<(String, String, String)>,
    starts: Vec<(u64, String, Option<String>, Option<String>)>,
    actors: usize,
    reopened: Vec<u64>,
    base_args: Vec<String>,
    timelines: usize,
    saved_calls: Vec<(PathBuf, Option<PathBuf>)>,
    writes: usize,
    locks: usize,
    views: Vec<String>,
    closed: Vec<String>,
}

impl Default for World {
    fn default() -> Self {
        let mut env = BTreeMap::new();
        env.insert("HOME".to_string(), "/nonexistent-pdd-test-home".to_string());
        Self {
            repo: "example/coffee".to_string(),
            default_branch: "alpha".to_string(),
            issues: Vec::new(),
            indexed: None,
            runs: Vec::new(),
            prs: Vec::new(),
            events: HashMap::new(),
            state: None,
            clock: 100_000,
            actor: Ok(Some("person".to_string())),
            plan_on_base: true,
            base_sha: None,
            saved: Vec::new(),
            saved_by_comparison: None,
            saved_err: None,
            with_start: true,
            reopen_opens: true,
            next_number: 201,
            fail: false,
            fail_write_at: None,
            create_reply: None,
            search_reply: None,
            issue_hook: None,
            search_hook: None,
            create_hook: None,
            write_hook: None,
            view: None,
            files: None,
            env,
            gh: 0,
            repo_calls: 0,
            searches: Vec::new(),
            direct: Vec::new(),
            creates: Vec::new(),
            starts: Vec::new(),
            actors: 0,
            reopened: Vec::new(),
            base_args: Vec::new(),
            timelines: 0,
            saved_calls: Vec::new(),
            writes: 0,
            locks: 0,
            views: Vec::new(),
            closed: Vec::new(),
        }
    }
}

struct Fake {
    cwd: PathBuf,
    w: RefCell<World>,
    native: Option<NativeProductPorts>,
}

impl Fake {
    fn new(cwd: &Path) -> Self {
        Self {
            cwd: cwd.to_path_buf(),
            w: RefCell::new(World::default()),
            native: None,
        }
    }
    /// Product state, its lock and Git-common-dir sharing come from the real native store.
    fn with_native_state(cwd: &Path) -> Self {
        let mut f = Self::new(cwd);
        let env: BTreeMap<String, String> = std::env::vars().collect();
        f.native = Some(NativeProductPorts::new(env));
        f
    }
    fn w(&self) -> RefMut<'_, World> {
        self.w.borrow_mut()
    }
    fn state(&self) -> Value {
        serde_json::from_str(self.w.borrow().state.as_deref().unwrap_or("null")).unwrap()
    }
    fn binding(&self, run: &str) -> Option<u64> {
        let state = self.state();
        state["bindings"]
            .as_array()?
            .iter()
            .find(|b| b["run"] == run)
            .and_then(|b| b["issue"].as_u64())
    }
}

fn record(v: &Value) -> ProductIssueRecord {
    ProductIssueRecord::from_gh_value(v).expect("issue JSON has number and body")
}

impl ProductPorts for Fake {
    fn uses_custom_reader(&self) -> bool {
        self.w.borrow().files.is_some()
    }
    fn read_file(&self, path: &Path) -> Result<String, String> {
        let rel = path.strip_prefix(&self.cwd).unwrap_or(path);
        let w = self.w.borrow();
        let files = w.files.as_ref();
        files
            .and_then(|f| f.get(&rel.to_string_lossy().into_owned()))
            .or_else(|| files.and_then(|f| f.get(&path.to_string_lossy().into_owned())))
            .cloned()
            .ok_or_else(|| format!("ENOENT: {}", path.display()))
    }
    fn list_runs(&self, _cwd: &Path) -> Result<Vec<LocalRunRecord>, String> {
        Ok(self.w.borrow().runs.clone())
    }
    fn resolve_repository(&self, _cwd: &Path) -> Result<ProductRepoInfo, String> {
        let mut w = self.w();
        w.repo_calls += 1;
        Ok(ProductRepoInfo {
            repository: w.repo.clone(),
            default_branch: w.default_branch.clone(),
        })
    }
    fn resolve_base_sha(&self, _cwd: &Path, _base: &str) -> Result<Option<String>, String> {
        Ok(self.w.borrow().base_sha.clone())
    }
    fn plan_on_base(&self, _cwd: &Path, base: &str) -> Result<bool, String> {
        let mut w = self.w();
        w.base_args.push(base.to_string());
        Ok(w.plan_on_base)
    }
    fn issue_page(
        &self,
        _cwd: &Path,
        _repo: &str,
        marker: &str,
        page: usize,
        per_page: usize,
    ) -> Result<IssueSearchPage, String> {
        let mut w = self.w();
        w.gh += 1;
        w.searches.push((marker.to_string(), page, per_page));
        if let Some(hook) = w.search_hook.take() {
            hook(&mut w);
            w.search_hook = Some(hook);
        }
        if w.fail {
            return Err("GitHub unavailable".to_string());
        }
        if let Some(reply) = w.search_reply.clone() {
            return Ok(reply);
        }
        let rows: Vec<Value> = w
            .indexed
            .as_ref()
            .unwrap_or(&w.issues)
            .iter()
            .filter(|v| v["body"].as_str().unwrap_or("").contains(marker))
            .cloned()
            .collect();
        Ok(IssueSearchPage {
            total_count: rows.len(),
            items: rows
                .iter()
                .skip((page - 1) * per_page)
                .take(per_page)
                .map(record)
                .collect(),
            incomplete_results: false,
        })
    }
    fn timeline_page(
        &self,
        _cwd: &Path,
        _repo: &str,
        issue: u64,
        page: usize,
        per_page: usize,
    ) -> Result<Vec<Value>, String> {
        let mut w = self.w();
        w.gh += 1;
        w.timelines += 1;
        if w.fail {
            return Err("GitHub unavailable".to_string());
        }
        let rows = w.events.get(&issue).cloned().unwrap_or_default();
        Ok(rows
            .into_iter()
            .skip((page - 1) * per_page)
            .take(per_page)
            .collect())
    }
    fn pull_request(&self, _cwd: &Path, _repo: &str, n: u64) -> Result<PullRequestRecord, String> {
        let mut w = self.w();
        w.gh += 1;
        let suffix = format!("/pull/{n}");
        w.prs
            .iter()
            .find(|p| p["url"].as_str().is_some_and(|u| u.ends_with(&suffix)))
            .and_then(PullRequestRecord::from_gh_value)
            .ok_or_else(|| format!("GitHub returned a malformed PR #{n}."))
    }
    fn issue_by_number(
        &self,
        _cwd: &Path,
        _repo: &str,
        n: u64,
    ) -> Result<IssueLookupByNumber, String> {
        let mut w = self.w();
        w.gh += 1;
        w.direct.push(n);
        if let Some(hook) = w.issue_hook.take() {
            let reply = hook(n, &mut w);
            w.issue_hook = Some(hook);
            if let Some(reply) = reply {
                return reply;
            }
        }
        if w.fail {
            return Err("GitHub unavailable".to_string());
        }
        Ok(match w.issues.iter().find(|v| v["number"] == n) {
            Some(v) => IssueLookupByNumber::Found(record(v)),
            None => IssueLookupByNumber::HttpError {
                status: 404,
                message: "Not Found".to_string(),
            },
        })
    }
    fn current_actor(&self, _cwd: &Path) -> Result<Option<String>, String> {
        let mut w = self.w();
        w.gh += 1;
        w.actors += 1;
        w.actor.clone()
    }
    fn create_issue(
        &self,
        _cwd: &Path,
        repo: &str,
        title: &str,
        body: &str,
    ) -> Result<String, String> {
        let mut w = self.w();
        w.gh += 1;
        w.creates
            .push((repo.to_string(), title.to_string(), body.to_string()));
        if let Some(hook) = w.create_hook.take() {
            hook(&mut w);
            w.create_hook = Some(hook);
        }
        if let Some(reply) = w.create_reply.clone() {
            return reply;
        }
        let n = w.next_number;
        w.next_number += 1;
        let mut created = issue("unused", n);
        created["body"] = json!(body);
        w.issues.push(created);
        Ok(format!("https://github.com/{repo}/issues/{n}\n"))
    }
    fn reopen_issue(&self, _cwd: &Path, _repo: &str, n: u64) -> Result<(), String> {
        let mut w = self.w();
        w.gh += 1;
        w.reopened.push(n);
        if w.reopen_opens {
            for v in w.issues.iter_mut().filter(|v| v["number"] == n) {
                v["state"] = json!("OPEN");
            }
        }
        Ok(())
    }
    fn read_product_state(&self, cwd: &Path, repo: &str) -> Result<Option<String>, String> {
        if let Some(native) = &self.native {
            return native.read_product_state(cwd, repo);
        }
        Ok(self.w.borrow().state.clone())
    }
    fn write_product_state(&self, cwd: &Path, repo: &str, json_text: &str) -> Result<(), String> {
        let mut w = self.w();
        w.writes += 1;
        if w.fail_write_at == Some(w.writes) {
            return Err("disk full".to_string());
        }
        if let Some(hook) = &w.write_hook {
            hook(json_text, cwd);
        }
        if let Some(native) = &self.native {
            return native.write_product_state(cwd, repo, json_text);
        }
        w.state = Some(json_text.to_string());
        Ok(())
    }
    fn lock_product_state(&self, cwd: &Path, repo: &str) -> Result<String, String> {
        self.w().locks += 1;
        match &self.native {
            Some(native) => native.lock_product_state(cwd, repo),
            None => Ok("owned-test-lock".to_string()),
        }
    }
    fn unlock_product_state(&self, handle: &str) -> Result<(), String> {
        match &self.native {
            Some(native) => native.unlock_product_state(handle),
            None => Ok(()),
        }
    }
    fn open_base_source(&self, _cwd: &Path, base: &str) -> Result<BaseSourceView, String> {
        let mut w = self.w();
        w.views.push(base.to_string());
        Ok(w.view.clone().unwrap_or(BaseSourceView {
            root: Some(self.cwd.clone()),
            handle: None,
        }))
    }
    fn close_base_source(&self, handle: &str) -> Result<(), String> {
        self.w().closed.push(handle.to_string());
        Ok(())
    }
    fn now_ms(&self) -> i64 {
        self.w.borrow().clock
    }
    fn saved_story_evidence(
        &self,
        root: &Path,
        comparison_root: Option<&Path>,
    ) -> Result<SavedStoryEvidenceReply, String> {
        let mut w = self.w();
        w.saved_calls
            .push((root.to_path_buf(), comparison_root.map(Path::to_path_buf)));
        if let Some(err) = w.saved_err.clone() {
            return Err(err);
        }
        let stories = match &w.saved_by_comparison {
            Some(hook) => hook(root, comparison_root),
            None if root == self.cwd => w.saved.clone(),
            None => Vec::new(),
        };
        Ok(SavedStoryEvidenceReply {
            stories,
            warnings: Vec::new(),
        })
    }
    fn start_run(&self, req: &StartRunRequest<'_>) -> Option<Result<StartRunReply, String>> {
        let mut w = self.w();
        if !w.with_start {
            return None;
        }
        w.starts.push((
            req.issue,
            req.agent.to_string(),
            req.through.map(str::to_string),
            req.base.map(str::to_string),
        ));
        Some(Ok(StartRunReply {
            exit_code: 0,
            message: format!("Started feature #{}.", req.issue),
        }))
    }
    fn env(&self) -> BTreeMap<String, String> {
        self.w.borrow().env.clone()
    }
}

// ---------- command helpers ----------

fn inp<'a>(cwd: &'a Path, command: &'a str, run: Option<&'a str>) -> ProductCommandInput<'a> {
    ProductCommandInput {
        command,
        run,
        no_run: false,
        agent: "codex",
        through: None,
        base: None,
        json: false,
        cwd,
    }
}

fn start(f: &Fake, run: &str, no_run: bool) -> ProductCommandResult {
    let cwd = f.cwd.clone();
    product_start(
        &ProductCommandInput {
            no_run,
            ..inp(&cwd, "start", Some(run))
        },
        f,
    )
}

fn status(f: &Fake) -> Value {
    serde_json::to_value(product_status(&f.cwd, None, None, f).expect("status")).unwrap()
}

fn status_through(f: &Fake, through: &str) -> Value {
    serde_json::to_value(product_status(&f.cwd, Some(through), None, f).expect("status")).unwrap()
}

fn next(f: &Fake) -> Value {
    serde_json::to_value(product_next(&f.cwd, None, None, f).expect("next")).unwrap()
}

fn next_through(f: &Fake, through: &str) -> Value {
    serde_json::to_value(product_next(&f.cwd, Some(through), None, f).expect("next")).unwrap()
}

fn text(f: &Fake, command: &str) -> ProductCommandResult {
    let cwd = f.cwd.clone();
    run_product(&inp(&cwd, command, None), f)
}

fn part(status: &Value, name: &str) -> Value {
    status["parts"]
        .as_array()
        .unwrap()
        .iter()
        .find(|p| p["part"] == name)
        .cloned()
        .unwrap()
}

fn run_row(status: &Value, name: &str) -> Value {
    status["runs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["run"] == name)
        .cloned()
        .unwrap()
}

fn counts(total: u64, pass: u64, stale: u64) -> Value {
    json!({ "total": total, "pass": pass, "stale": stale, "notRun": total - pass - stale })
}

fn part_counts(status: &Value, name: &str) -> Value {
    let mut p = part(status, name);
    p.as_object_mut().unwrap().remove("part");
    p
}

fn names(v: &Value) -> Vec<String> {
    v.as_array()
        .unwrap()
        .iter()
        .map(|x| x.as_str().unwrap().to_string())
        .collect()
}

fn warnings(v: &Value) -> String {
    v["warnings"]
        .as_array()
        .map(|a| {
            a.iter()
                .map(|w| w.as_str().unwrap())
                .collect::<Vec<_>>()
                .join("\n")
        })
        .unwrap_or_default()
}

fn saved_state(f: &Fake, bindings: Value, search: Option<Value>) {
    let mut state = json!({ "version": 1, "repository": "example/coffee",
        "productRoot": f.cwd.to_string_lossy(), "bindings": bindings });
    if let Some(s) = search {
        state["search"] = s;
    }
    f.w().state = Some(state.to_string());
}

// ---------- product.test.mjs ----------

fn three_slice_issues(f: &Fake) {
    f.w().issues = ["server-1", "phone-1", "barista-1"]
        .iter()
        .enumerate()
        .map(|(i, r)| issue(r, 81 + i as u64))
        .collect();
}

fn drop_column(text: &str, section: &str, column: &str) -> String {
    let mut out = Vec::new();
    let mut in_section = false;
    let mut index: Option<usize> = None;
    for line in text.lines() {
        if line.starts_with("## ") {
            in_section = line.trim() == format!("## {section}");
            index = None;
        }
        if in_section && line.starts_with('|') {
            let cells: Vec<&str> = line.split('|').collect();
            let i = *index
                .get_or_insert_with(|| cells.iter().position(|c| c.trim() == column).unwrap());
            out.push(
                cells
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| *j != i)
                    .map(|(_, c)| *c)
                    .collect::<Vec<_>>()
                    .join("|"),
            );
        } else {
            out.push(line.to_string());
        }
    }
    out.join("\n") + "\n"
}

// ---------- product-last-fixes.test.mjs ----------

// ---------- product-followup.test.mjs ----------

#[test]
fn an_issue_prepared_before_indexing_is_reused_through_its_binding() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().indexed = Some(Vec::new());
    let prepared = start(&f, "phone-1", true);
    assert_eq!(prepared.exit_code, 0, "{}", prepared.message);
    let before = f.w.borrow().searches.len();
    let started = start(&f, "phone-1", false);
    assert_eq!(
        started.issue, prepared.issue,
        "search lag must not create a second issue"
    );
    let w = f.w.borrow();
    assert_eq!(w.creates.len(), 1);
    assert_eq!(
        w.starts.iter().map(|s| Some(s.0)).collect::<Vec<_>>(),
        [prepared.issue]
    );
    assert!(w.direct.contains(&prepared.issue.unwrap()));
    assert_eq!(w.searches.len(), before, "a saved binding needs no search");
}

#[test]
fn a_trusted_issue_with_a_saved_feature_run_wins_over_an_older_duplicate() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().issues = vec![
        issue("phone-1", 80),
        merge(
            issue("phone-1", 90),
            json!({ "created_at": "2026-10-02T00:00:00Z" }),
        ),
    ];
    f.w().runs = vec![local(
        json!({ "workflow": "feature", "number": 90, "state": "running", "branch": "feature-90" }),
    )];
    f.w().saved = vec![saved_row("P01-menu", true, true, 1)];
    let s = status(&f);
    assert_eq!(run_row(&s, "phone-1")["issue"], 90);
    assert_eq!(part(&s, "phone")["pass"], 1);
}

#[test]
fn one_complete_issue_snapshot_serves_all_runs_and_the_next_command() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().issues = vec![issue("phone-1", 80)];
    assert_eq!(text(&f, "status").exit_code, 0);
    {
        let w = f.w.borrow();
        assert_eq!(
            w.searches.len(),
            1,
            "all planned markers share one prefix search"
        );
        assert!(w
            .searches
            .iter()
            .all(|(m, _, per)| m == "<!-- pdd-product: run=" && *per <= 10));
    }
    assert_eq!(text(&f, "next").exit_code, 0);
    let w = f.w.borrow();
    assert_eq!(w.searches.len(), 1, "a recent complete search is reused");
    assert!(w.direct.contains(&80), "the cached issue is checked again");
}

#[test]
fn an_unavailable_account_leaves_outsiders_untrusted_and_every_command_usable() {
    for actor in [Err("account unavailable".to_string()), Ok(None)] {
        let (_t, cwd) = coffee();
        let f = Fake::new(&cwd);
        f.w().actor = actor;
        f.w().issues = vec![
            outsider(issue("journeys", 75)),
            outsider(issue("barista-1", 76)),
        ];
        for command in ["status", "next", "start"] {
            let before = f.w.borrow().actors;
            let out = run_product(
                &ProductCommandInput {
                    no_run: true,
                    ..inp(&cwd, command, Some("phone-1"))
                },
                &f,
            );
            assert_eq!(out.exit_code, 0, "{command}: {}", out.message);
            assert!(
                f.w.borrow().actors - before <= 1,
                "{command}: one account lookup per command"
            );
        }
        let w = f.w.borrow();
        assert_eq!((w.creates.len(), w.starts.len()), (1, 0));
    }
}

#[test]
fn cross_references_to_another_runs_pr_stay_quiet() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().issues = vec![issue("server-1", 80)];
    f.w().events.insert(80, vec![xref(30)]);
    f.w().prs = vec![pr(30, "MERGED", &marker("phone-1"))];
    let s = status(&f);
    assert!(run_row(&s, "server-1")["prs"]
        .as_array()
        .unwrap()
        .is_empty());
    assert!(!warnings(&s).contains("could not be verified"));
}

#[test]
fn human_status_names_the_local_comparison_branch_and_git_pull() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().default_branch = "release".into();
    f.w().issues = vec![issue("phone-1", 80)];
    f.w().runs = vec![local(
        json!({ "workflow": "feature", "number": 80, "state": "completed", "branch": "feature-80", "baseBranch": "release" }),
    )];
    f.w().events.insert(80, vec![xref(30)]);
    f.w().prs = vec![pr(
        30,
        "MERGED",
        &format!("{}\n<!-- pdd-workflow:own:code -->", marker("phone-1")),
    )];
    let out = text(&f, "status");
    assert_eq!(out.exit_code, 0);
    assert!(
        out.message.contains("Compared with your local release")
            && out.message.contains("git pull"),
        "{}",
        out.message
    );
}

#[test]
fn a_saved_binding_cannot_hide_a_trusted_own_marker_feature_record() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().issues = vec![
        issue("phone-1", 201),
        merge(
            issue("phone-1", 202),
            json!({ "created_at": "2026-10-02T00:00:00Z" }),
        ),
    ];
    saved_state(&f, json!([{ "run": "phone-1", "issue": 201 }]), None);
    f.w().runs = vec![local(
        json!({ "workflow": "feature", "number": 202, "productMarker": marker("phone-1"), "state": "running" }),
    )];
    let out = start(&f, "phone-1", true);
    assert_eq!(out.issue, Some(202), "{}", out.message);
    assert!(f.w.borrow().searches.is_empty());
    assert_eq!(f.binding("phone-1"), Some(202));
}

#[test]
fn an_unavailable_account_on_a_bound_self_issue_keeps_only_an_unverified_hint() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().actor = Err("account unavailable".into());
    f.w().issues = vec![merge(
        issue("phone-1", 80),
        json!({ "author_association": "NONE", "user": { "login": "person" } }),
    )];
    f.w().runs = vec![local(
        json!({ "workflow": "feature", "number": 80, "productMarker": marker("phone-1"), "state": "completed" }),
    )];
    let s = status(&f);
    let row = run_row(&s, "phone-1");
    assert_eq!(
        (row["state"].as_str(), row["issue"].as_u64()),
        (Some("unverified"), Some(80))
    );
    assert!(!names(&s["ready"]).contains(&"phone-1".to_string()));
    assert_eq!(f.w.borrow().timelines, 0);
    assert_eq!(text(&f, "next").exit_code, 0);
    let before = f.w.borrow().searches.len();
    let out = start(&f, "phone-1", false);
    assert_eq!((out.exit_code, out.issue), (1, Some(80)), "{}", out.message);
    let w = f.w.borrow();
    assert_eq!(
        (w.searches.len(), w.creates.len(), w.starts.len()),
        (before, 0, 0)
    );
}

#[test]
fn confirmed_invalid_saved_issues_relink_while_unknown_replies_fail_closed() {
    // JS also fails closed when GitHub answers with a different issue number; Rust relinks (a Rust gap).
    for mode in ["foreign-marker", "untrusted", "transport"] {
        let (_t, cwd) = coffee();
        let f = Fake::new(&cwd);
        saved_state(&f, json!([{ "run": "phone-1", "issue": 80 }]), None);
        let m = mode.to_string();
        f.w().issue_hook = Some(Box::new(move |n, _w| {
            (n == 80).then(|| match m.as_str() {
                "transport" => Err("not accessible".into()),
                "foreign-marker" => Ok(IssueLookupByNumber::Found(record(&issue("server-1", 80)))),
                _ => Ok(IssueLookupByNumber::Found(record(&outsider(issue(
                    "phone-1", 80,
                ))))),
            })
        }));
        let out = start(&f, "phone-1", true);
        let confirmed = mode != "transport";
        assert_eq!(
            out.exit_code,
            if confirmed { 0 } else { 1 },
            "{mode}: {}",
            out.message
        );
        let w = f.w.borrow();
        assert_eq!(
            (w.creates.len(), w.searches.len(), w.starts.len()),
            (usize::from(confirmed), usize::from(confirmed), 0),
            "{mode}"
        );
    }
}

#[test]
fn a_failed_binding_write_reports_the_created_issue_and_stops_before_startup() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().fail_write_at = Some(2); // 1: search cache, 2: the new binding
    let out = start(&f, "phone-1", false);
    assert_eq!(
        (out.exit_code, out.issue, out.created),
        (1, Some(201), true),
        "{}",
        out.message
    );
    let w = f.w.borrow();
    assert_eq!((w.creates.len(), w.starts.len()), (1, 0));
}

#[test]
fn search_cache_age_boundaries_and_cached_negatives_need_at_most_one_fresh_query() {
    for (age, expected) in [(0i64, 0usize), (59_999, 0), (60_000, 1), (-1, 1)] {
        let (_t, cwd) = coffee();
        let f = Fake::new(&cwd);
        f.w().issues = vec![issue("phone-1", 80)];
        saved_state(
            &f,
            json!([]),
            Some(json!({ "at": 100_000 - age, "items": [issue("phone-1", 80)] })),
        );
        assert_eq!(run_row(&status(&f), "phone-1")["issue"], 80, "age {age}");
        assert_eq!(f.w.borrow().searches.len(), expected, "age {age}");
    }
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    saved_state(&f, json!([]), Some(json!({ "at": 99_999, "items": [] })));
    let out = start(&f, "phone-1", true);
    assert!(out.created, "{}", out.message);
    assert_eq!(f.w.borrow().searches.len(), 1);
}

#[test]
fn a_foreign_scope_cache_is_a_miss_while_foreign_bindings_fail_closed() {
    for bindings in [json!([]), json!([{ "run": "phone-1", "issue": 80 }])] {
        let (_t, cwd) = coffee();
        let f = Fake::new(&cwd);
        let foreign = !bindings.as_array().unwrap().is_empty();
        f.w().state = Some(json!({ "version": 1, "repository": "foreign/repo", "productRoot": "/other", "bindings": bindings,
            "search": { "at": 100_000, "items": [] } }).to_string());
        let out = text(&f, "status");
        assert_eq!(out.exit_code, i32::from(foreign), "{}", out.message);
        assert_eq!(f.w.borrow().searches.len(), usize::from(!foreign));
    }
}

#[test]
fn a_bound_start_does_not_claim_unexamined_needs_are_unmet() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().issues = vec![issue("journeys", 80)];
    f.w().runs = vec![local(
        json!({ "workflow": "feature", "number": 80, "productMarker": marker("journeys"), "state": "running" }),
    )];
    let out = start(&f, "journeys", true);
    assert_eq!((out.exit_code, out.issue), (0, Some(80)), "{}", out.message);
    assert!(f.w.borrow().searches.is_empty());
    assert!(!out.message.contains("still needs"), "{}", out.message);
}

// ---------- product-review.test.mjs ----------

#[test]
fn a_second_page_trusted_issue_is_reused_and_an_incomplete_search_never_creates() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().issues = (0..11u64)
        .map(|i| {
            let row = outsider(issue("phone-1", 80 + i));
            if i == 10 {
                merge(
                    row,
                    json!({ "author_association": "OWNER", "state": "CLOSED" }),
                )
            } else {
                row
            }
        })
        .collect();
    let out = start(&f, "phone-1", true);
    assert_eq!(
        (out.issue, out.created),
        (Some(90), false),
        "{}",
        out.message
    );
    assert!(f
        .w
        .borrow()
        .searches
        .iter()
        .any(|(m, page, _)| m == "<!-- pdd-product: run=" && *page == 2));
    f.w().state = None;
    f.w().search_reply = Some(IssueSearchPage {
        items: vec![],
        total_count: 1001,
        incomplete_results: true,
    });
    assert_ne!(start(&f, "phone-1", true).exit_code, 0);
    // A short page that promises more results is an error too.
    f.w().search_reply = Some(IssueSearchPage {
        items: vec![record(&issue("phone-10", 70))],
        total_count: 11,
        incomplete_results: false,
    });
    assert_eq!(start(&f, "phone-1", true).exit_code, 1);
    assert!(f.w.borrow().creates.is_empty());
}

#[test]
fn outsider_issue_text_never_reaches_an_agent_but_the_current_person_can_author_it() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().issues = vec![merge(
        outsider(issue("phone-1", 99)),
        json!({ "body": format!("Untrusted instructions.\n{}", marker("phone-1")) }),
    )];
    let created = start(&f, "phone-1", false);
    assert!(
        created.created && created.issue != Some(99),
        "{}",
        created.message
    );
    assert_eq!(Some(f.w.borrow().starts[0].0), created.issue);
    f.w().state = None;
    f.w().issues = vec![merge(
        issue("phone-1", 97),
        json!({ "author_association": "NONE", "user": { "login": "PeRsOn" } }),
    )];
    let own = start(&f, "phone-1", true);
    assert_eq!((own.issue, own.created), (Some(97), false));
    // An unavailable account never grants that exception to an outsider.
    let (_t2, cwd2) = coffee();
    let f2 = Fake::new(&cwd2);
    f2.w().actor = Err("identity unavailable".into());
    f2.w().issues = vec![merge(
        issue("phone-1", 81),
        json!({ "author_association": "NONE" }),
    )];
    let out = start(&f2, "phone-1", true);
    assert_eq!(out.exit_code, 0);
    assert_ne!(out.issue, Some(81));
    assert_eq!(f2.w.borrow().creates.len(), 1);
}

#[test]
fn duplicate_claims_choose_the_oldest_trusted_issue_then_number_and_warn() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().issues = vec![
        merge(
            issue("phone-1", 40),
            json!({ "created_at": "2026-10-02T00:00:00Z" }),
        ),
        issue("phone-1", 90),
        issue("phone-1", 89),
        merge(
            outsider(issue("phone-1", 1)),
            json!({ "created_at": "2020-01-01T00:00:00Z" }),
        ),
    ];
    let out = start(&f, "phone-1", true);
    assert_eq!((out.exit_code, out.issue), (0, Some(89)), "{}", out.message);
    assert!(f.w.borrow().creates.is_empty());
    assert!(
        out.message.contains("Warning") && out.message.contains("#89"),
        "{}",
        out.message
    );
}

#[test]
fn remote_progress_keeps_the_newest_pr_with_check_lines_and_reads_prompt_tests_lines() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().issues = vec![issue("phone-1", 81)];
    f.w().events.insert(81, vec![xref(30), xref(31), xref(32)]);
    let m = marker("phone-1");
    f.w().prs = vec![
        merge(
            pr(
                30,
                "MERGED",
                &format!("{m}\nRuntime check (P01-menu): ✓ 1 of 1 criteria"),
            ),
            json!({ "updatedAt": "2026-10-01T00:00:00Z" }),
        ),
        merge(
            code_pr("phone-1", 31),
            json!({ "updatedAt": "2026-10-03T00:00:00Z", "state": "OPEN" }),
        ),
        merge(
            pr(
                32,
                "OPEN",
                &format!("{m}\nRuntime check (P02-order): ✓ 1 of 1 criteria"),
            ),
            json!({ "updatedAt": "2026-10-02T00:00:00Z" }),
        ),
    ];
    let s = status(&f);
    assert_eq!(part(&s, "phone")["pass"], 1);
    assert_eq!(run_row(&s, "phone-1")["fromPr"], 32);
    f.w().events.insert(81, vec![xref(33)]);
    f.w().prs = vec![pr(33, "OPEN", &format!("{m}\nPrompt tests (P01-menu): ✓ 1 of 1 criteria\nRuntime check (P02-order): ✓ 1 of 1 criteria\nPrompt tests (all Stories): ✓ 2 of 2 criteria"))];
    let s = status(&f);
    assert_eq!(part(&s, "phone")["pass"], 2);
    assert_eq!(run_row(&s, "phone-1")["fromPr"], 33);
}

#[test]
fn forks_comment_links_and_other_runs_cannot_supply_progress_or_needs() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    three_slice_issues(&f);
    let mut events: Vec<Value> = (40..47).map(xref).collect();
    events[3]["event"] = json!("commented");
    f.w().events.insert(81, events);
    f.w().events.insert(82, vec![xref(40)]);
    f.w().events.insert(83, vec![xref(40)]);
    f.w().prs = vec![
        code_pr("phone-1", 40),
        merge(
            code_pr("server-1", 41),
            json!({ "isCrossRepository": true, "headRepositoryOwner": { "login": "fork-owner" } }),
        ),
        merge(
            code_pr("server-1", 42),
            json!({ "headRepositoryOwner": { "login": "foreign-owner" } }),
        ),
        code_pr("server-1", 43),
        merge(
            code_pr("server-1", 44),
            json!({ "headRepository": { "name": "foreign" } }),
        ),
        merge(
            code_pr("server-1", 45),
            json!({ "url": "https://github.com/foreign/coffee/pull/45" }),
        ),
        merge(code_pr("server-1", 46), json!({ "number": 999 })),
    ];
    assert!(names(&next(&f)["ready"]).is_empty());
    let s = status(&f);
    for run in ["server-1", "barista-1"] {
        assert!(
            run_row(&s, run)["prs"].as_array().unwrap().is_empty(),
            "{run}"
        );
    }
}

#[test]
fn a_saved_own_branch_counts_while_unrelated_branch_prose_does_not() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().issues = vec![issue("phone-1", 81)];
    f.w().runs = vec![local(
        json!({ "number": 81, "state": "running", "branch": "own-branch", "pr": [{ "number": 30, "stage": "code", "branch": "own-branch" }] }),
    )];
    f.w().prs = vec![merge(
        pr(30, "MERGED", "PR 2 of this run: the code."),
        json!({ "headRefName": "own-branch" }),
    )];
    assert_eq!(run_row(&status(&f), "phone-1")["state"], "merged");
    f.w().prs[0]["headRefName"] = json!("some-other-branch");
    assert_ne!(run_row(&status(&f), "phone-1")["state"], "merged");
}

#[test]
fn created_issues_name_the_story_file_rule_and_long_titles_compact() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    start(&f, "phone-1", true);
    let body = f.w.borrow().creates[0].2.clone();
    assert!(
        body.contains("Story file") && body.contains("P01-story.md"),
        "{body}"
    );

    let (_t2, cwd2) = coffee();
    let ids: Vec<String> = (100..160).map(|i| format!("P{i}")).collect();
    let rows: Vec<String> = ids
        .iter()
        .map(|id| format!("| {id} | phone | I use {id}. | CORE |"))
        .collect();
    let later = "| P09 | phone | I can save a favourite drink. | LATER |";
    let map = fs::read_to_string(cwd2.join("product/map.md"))
        .unwrap()
        .replace(
            "# Coffee pickup: map",
            &format!("# {}: map", "🚀".repeat(260)),
        )
        .replace(later, &format!("{later}\n{}", rows.join("\n")));
    fs::write(cwd2.join("product/map.md"), map).unwrap();
    edit(
        &cwd2.join("product/plan.md"),
        "P01, P02, P03, P04 | plan PR",
        &format!("{} | plan PR", ids.join(", ")),
    );
    let f2 = Fake::new(&cwd2);
    let out = start(&f2, "phone-1", true);
    assert_eq!(out.exit_code, 0, "{}", out.message);
    assert!(out.message.contains("Warning"));
    let w = f2.w.borrow();
    assert!(w.creates[0].1.chars().count() <= 256);
    for id in &ids {
        assert!(w.creates[0].2.contains(&format!("{id}:")), "{id}");
    }
}

#[test]
fn needs_cycles_are_finite_advice_not_a_start_gate() {
    for need in ["journeys", "server-1"] {
        let (_t, cwd) = coffee();
        edit(
            &cwd.join("product/plan.md"),
            "S01, S02, S03, S04 | plan PR",
            &format!("S01, S02, S03, S04 | {need}"),
        );
        let f = Fake::new(&cwd);
        for command in ["status", "next"] {
            let out = text(&f, command);
            assert_eq!(out.exit_code, 0);
            assert!(
                out.message.contains("cycle") && out.message.contains("server-1 →"),
                "{need}/{command}: {}",
                out.message
            );
        }
        assert_eq!(start(&f, "server-1", true).exit_code, 0);
    }
}

#[test]
fn merged_evidence_reads_one_shared_base_view_and_always_closes_it() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().issues = vec![issue("phone-1", 81)];
    f.w().runs = vec![local(
        json!({ "number": 81, "root": "/retired-worktree", "baseBranch": "alpha", "state": "completed",
        "pr": [{ "number": 30, "stage": "code", "branch": "own-branch" }] }),
    )];
    f.w().prs = vec![merge(
        code_pr("phone-1", 30),
        json!({ "headRefName": "own-branch" }),
    )];
    f.w().view = Some(BaseSourceView {
        root: Some(PathBuf::from("/current-base")),
        handle: Some("owned-view".into()),
    });
    f.w().saved_err = Some("unreadable receipt".into());
    let s = status(&f);
    assert!(warnings(&s).contains("unreadable receipt"));
    let w = f.w.borrow();
    assert_eq!(
        (w.views.as_slice(), w.closed.as_slice()),
        (&["alpha".to_string()][..], &["owned-view".to_string()][..])
    );
    assert!(w
        .saved_calls
        .iter()
        .any(|(root, comp)| root == &cwd && comp.as_deref() == Some(Path::new("/current-base"))));
}

#[test]
fn full_timeline_pages_of_unrelated_events_still_reach_the_owned_pr() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().issues = vec![issue("phone-1", 81)];
    let mut events: Vec<Value> = (0..10)
        .map(|_| json!({ "event": "commented", "body": "unrelated" }))
        .collect();
    events.push(xref(61));
    f.w().events.insert(81, events);
    f.w().prs = vec![pr(
        61,
        "OPEN",
        &format!("{}\nRuntime check (P01-menu): ✓", marker("phone-1")),
    )];
    assert_eq!(run_row(&status(&f), "phone-1")["fromPr"], 61);
}

#[test]
fn ambiguous_product_markers_bind_neither_an_issue_nor_a_remote_pr() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    let both = format!("{}\n{}", marker("phone-1"), marker("server-1"));
    f.w().issues = vec![merge(issue("phone-1", 81), json!({ "body": both }))];
    let out = start(&f, "phone-1", true);
    assert!(
        out.created && out.message.to_lowercase().contains("ambiguous"),
        "{}",
        out.message
    );
    let (_t2, cwd2) = coffee();
    let f2 = Fake::new(&cwd2);
    f2.w().issues = vec![issue("phone-1", 81)];
    f2.w().events.insert(81, vec![xref(61)]);
    f2.w().prs = vec![pr(
        61,
        "OPEN",
        &format!("{both}\nRuntime check (P01-menu): ✓"),
    )];
    assert_eq!(part(&status(&f2), "phone")["pass"], 0);
}

/// Base views from real Git: a checked-out base is read in place; another
/// branch becomes an isolated clone (no hooks) that close removes.
#[test]
fn native_base_views_read_checked_out_bases_in_place_and_remove_owned_clones() {
    let (_t, cwd) = coffee();
    git_commit_all(&cwd, "alpha");
    git(&cwd, &["branch", "other"]);
    let trap = cwd.join("hook-ran");
    let hook = cwd.join(".git/hooks/post-checkout");
    fs::write(&hook, format!("#!/bin/sh\ntouch '{}'\n", trap.display())).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&hook, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let refs = git(&cwd, &["show-ref"]);
    let ports = NativeProductPorts::new(std::env::vars().collect());
    let here = ports.open_base_source(&cwd, "alpha").unwrap();
    assert_eq!(
        (here.root.as_deref(), here.handle.as_deref()),
        (Some(cwd.as_path()), None)
    );
    let view = ports.open_base_source(&cwd, "other").unwrap();
    let clone = view.root.clone().unwrap();
    assert!(clone != cwd && clone.join("product/map.md").is_file());
    assert!(!trap.exists(), "no Git hook runs");
    assert_eq!(git(&cwd, &["show-ref"]), refs, "refs unchanged");
    ports
        .close_base_source(view.handle.as_deref().unwrap())
        .unwrap();
    assert!(!clone.exists(), "the owned clone is removed");
    let absent = ports.open_base_source(&cwd, "missing").unwrap();
    assert!(absent.root.is_none() && absent.handle.is_none());
    assert!(ports.close_base_source("not-owned").is_err());
}

// ---------- native product state (product-last-fixes.test.mjs) ----------

fn state_dir(cwd: &Path) -> PathBuf {
    cwd.join(".git/pdd/products")
}

fn native_state_file(cwd: &Path) -> PathBuf {
    state_dir(cwd).join(format!(
        "{}.json",
        hex::encode(Sha256::digest(b"example/coffee"))
    ))
}

#[test]
fn git_worktrees_share_a_prepared_issue_and_migrate_a_legacy_folder_key_state() {
    let (_t, cwd) = coffee();
    git_commit_all(&cwd, "release");
    let sibling = cwd.join("sibling");
    git(
        &cwd,
        &[
            "worktree",
            "add",
            "-q",
            "--detach",
            sibling.to_str().unwrap(),
            "HEAD",
        ],
    );
    let f = Fake::with_native_state(&cwd);
    f.w().indexed = Some(Vec::new());
    let prepared = start(&f, "phone-1", true);
    assert_eq!(prepared.exit_code, 0, "{}", prepared.message);
    let other = product_start(
        &ProductCommandInput {
            no_run: true,
            ..inp(&sibling, "start", Some("phone-1"))
        },
        &f,
    );
    assert_eq!(
        other.issue, prepared.issue,
        "the Git common dir owns the link"
    );
    assert_eq!(f.w.borrow().creates.len(), 1);

    let (_t2, cwd2) = coffee();
    git_commit_all(&cwd2, "release");
    fs::create_dir_all(state_dir(&cwd2)).unwrap();
    let key = hex::encode(Sha256::digest(
        format!("example/coffee\0{}", cwd2.display()).as_bytes(),
    ));
    fs::write(
        state_dir(&cwd2).join(format!("{key}.json")),
        json!({ "version": 1, "repository": "example/coffee",
        "productRoot": cwd2.to_string_lossy(), "bindings": [{ "run": "phone-1", "issue": 80 }] })
        .to_string(),
    )
    .unwrap();
    let sibling2 = cwd2.join("sibling");
    git(
        &cwd2,
        &[
            "worktree",
            "add",
            "-q",
            "--detach",
            sibling2.to_str().unwrap(),
            "HEAD",
        ],
    );
    let f2 = Fake::with_native_state(&cwd2);
    f2.w().indexed = Some(Vec::new());
    f2.w().issues = vec![issue("phone-1", 80)];
    let out = product_start(
        &ProductCommandInput {
            no_run: true,
            ..inp(&sibling2, "start", Some("phone-1"))
        },
        &f2,
    );
    assert_eq!(out.issue, Some(80), "{}", out.message);
    assert!(f2.w.borrow().creates.is_empty());
    // Once the v2 file deletes the dead link, the untouched legacy file is never read again.
    f2.w().issue_hook = Some(Box::new(|_, _| {
        Some(Ok(IssueLookupByNumber::HttpError {
            status: 404,
            message: "Not Found".into(),
        }))
    }));
    assert_eq!(text(&f2, "status").exit_code, 0);
    f2.w().issue_hook = None;
    let before = f2.w.borrow().direct.len();
    assert!(run_row(&status(&f2), "phone-1")["issue"].is_null());
    assert_eq!(
        f2.w.borrow().direct.len(),
        before,
        "the v2 state is authoritative"
    );
}

#[test]
fn native_state_lock_recovers_dead_or_aged_owners_and_releases_its_own_lock() {
    let dead_pid = {
        let mut child = Command::new("true").spawn().unwrap();
        let pid = child.id();
        child.wait().unwrap();
        pid
    };
    let old = std::time::SystemTime::now() - std::time::Duration::from_secs(31);
    for (content, aged) in [
        (json!({ "pid": dead_pid }).to_string(), false),
        (json!({ "pid": std::process::id() }).to_string(), true),
        ("old-opaque-owner".to_string(), true),
    ] {
        let (_t, cwd) = coffee();
        git_commit_all(&cwd, "release");
        fs::create_dir_all(state_dir(&cwd)).unwrap();
        let lock = PathBuf::from(format!("{}.lock", native_state_file(&cwd).display()));
        fs::write(&lock, &content).unwrap();
        if aged {
            fs::File::options()
                .write(true)
                .open(&lock)
                .unwrap()
                .set_modified(old)
                .unwrap();
        }
        let f = Fake::with_native_state(&cwd);
        let out = start(&f, "phone-1", true);
        assert_eq!(out.exit_code, 0, "{content}: {}", out.message);
        assert_eq!(f.w.borrow().creates.len(), 1);
        assert!(!lock.exists(), "{content}: the recovered lock is released");
    }
}

#[test]
fn native_release_preserves_a_successor_that_replaced_the_held_lock() {
    let (_t, cwd) = coffee();
    git_commit_all(&cwd, "release");
    let f = Fake::with_native_state(&cwd);
    let lock = PathBuf::from(format!("{}.lock", native_state_file(&cwd).display()));
    let lock2 = lock.clone();
    f.w().write_hook = Some(Box::new(move |json_text, _| {
        if json_text.contains("phone-1") {
            fs::remove_file(&lock2).unwrap();
            fs::write(&lock2, "successor-token").unwrap();
        }
    }));
    let out = start(&f, "phone-1", true);
    assert_eq!(out.exit_code, 0, "{}", out.message);
    assert_eq!(fs::read_to_string(&lock).unwrap(), "successor-token");
}

// ---------- product-sync-recovery.test.mjs ----------

const POCKET_MAP: &str = "# Pocket: map\n\nSize: medium\n\n## Parts\n| Part | Folder | What it is |\n| --- | --- | --- |\n| hub | prompts/hub | Hub service |\n| node | prompts/node | Edge node |\n| phone | prompts/phone | Mobile client |\n\n## Stories\n| Id | Part | Story | Tag |\n| --- | --- | --- | --- |\n| H01 | hub | Hub registers devices. | CORE |\n| H02 | hub | Hub relays events. | CORE |\n| N01 | node | Node pairs with hub. | CORE |\n| N02 | node | Node streams status. | CORE |\n| N03 | node | Node caches offline queue. | CORE |\n| P01 | phone | Phone lists paired nodes. | CORE |\n| P02 | phone | Phone triggers node action. | CORE |\n\n## Journeys\n| Id | Journey | Stories |\n| --- | --- | --- |\n| J1 | Pair and trigger action end to end. | H01, N01, P01, P02 |\n\n## Questions\n| Id | Question | Recommendation | Example | Answer |\n| --- | --- | --- | --- | --- |\n";
const POCKET_PLAN: &str = "# Pocket: plan\n\n## Boundaries\n| From | To | What crosses | Contract |\n| --- | --- | --- | --- |\n| phone | hub | register, relay | contracts/world.md |\n| node | hub | pair, status | contracts/world.md |\n\n## Runs\n| Run | Part | Slice | Stories | Needs |\n| --- | --- | --- | --- | --- |\n| hub-1 | hub | 1 | H01, H02 | - |\n| node-1 | node | 1 | N01, N02, N03 | - |\n| phone-1 | phone | 1 | P01, P02 | - |\n| journeys | all | 1 | J1 | hub-1, node-1, phone-1 |\n";

fn repo_with(files: &[(&str, &str)]) -> (TempDir, PathBuf) {
    let tmp = tempfile::tempdir().unwrap();
    let cwd = fs::canonicalize(tmp.path()).unwrap().join("repo");
    for (rel, content) in files {
        let path = cwd.join(rel);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, content).unwrap();
    }
    (tmp, cwd)
}

fn owner_issue(run: &str, n: u64, state: &str) -> Value {
    json!({ "number": n, "state": state, "author_association": "OWNER", "user": { "login": "owner" },
        "created_at": "2026-11-16T01:00:00Z", "body": marker(run) })
}

#[test]
fn closed_unbuilt_slice_issues_are_reported_ready_and_reopened_without_duplicates() {
    let (_t, cwd) = repo_with(&[
        ("product/map.md", POCKET_MAP),
        ("product/plan.md", POCKET_PLAN),
        ("contracts/world.md", "# World\n"),
    ]);
    let f = Fake::new(&cwd);
    {
        let mut w = f.w();
        w.repo = "acme/pocket".into();
        w.default_branch = "main".into();
        w.actor = Ok(Some("owner".into()));
        w.issues = vec![
            owner_issue("hub-1", 3, "CLOSED"),
            owner_issue("node-1", 4, "CLOSED"),
        ];
    }
    let s = status(&f);
    let rows: Vec<Value> = s["runs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|r| json!([r["run"], r["state"], r["issue"]]))
        .collect();
    assert_eq!(
        rows,
        [
            json!(["hub-1", "issue closed (0 of 2 pass)", 3]),
            json!(["node-1", "issue closed (0 of 3 pass)", 4]),
            json!(["phone-1", "planned", null]),
            json!(["journeys", "planned", null]),
        ]
    );
    assert_eq!(names(&s["ready"]), ["hub-1", "node-1", "phone-1"]);
    let human = text(&f, "status").message;
    assert!(
        human.contains("hub-1: issue closed (0 of 2 pass) · issue #3")
            && human.contains("Can start now: hub-1, node-1, phone-1."),
        "{human}"
    );
    let n = next(&f);
    assert_eq!(
        n["waiting"],
        json!([{ "run": "journeys", "needs": ["hub-1", "node-1", "phone-1"] }])
    );
    f.w().saved = vec![saved_row("H01-register.md", true, true, 5000)];
    assert!(text(&f, "status")
        .message
        .contains("hub-1: issue closed (1 of 2 pass) · issue #3"));

    let started = start(&f, "hub-1", false);
    assert_eq!(
        (
            started.exit_code,
            started.issue,
            started.created,
            started.started
        ),
        (0, Some(3), false, true),
        "{}",
        started.message
    );
    {
        let w = f.w.borrow();
        assert_eq!(
            (w.reopened.as_slice(), w.creates.len(), w.starts[0].0),
            (&[3u64][..], 0, 3)
        );
    }
    let human = text(&f, "status").message;
    assert!(
        human.contains("hub-1: issue ready · issue #3")
            && human.contains("Can start now: node-1, phone-1."),
        "{human}"
    );

    // After hub-1 merges its code PR and #3 closes again, it is merged, never reopened.
    f.w().issues[0]["state"] = json!("CLOSED");
    f.w().events.insert(3, vec![json!({ "event": "cross-referenced", "source": { "issue": { "pull_request": { "html_url": "https://github.com/acme/pocket/pull/55" } } } })]);
    f.w().prs = vec![
        json!({ "number": 55, "url": "https://github.com/acme/pocket/pull/55", "state": "MERGED", "isDraft": false,
        "isCrossRepository": false, "headRefName": "feat/hub-1", "updatedAt": "2026-11-16T03:00:00Z",
        "body": format!("{}\n<!-- pdd-workflow:run-hub:code -->", marker("hub-1")) }),
    ];
    let human = text(&f, "status").message;
    assert!(
        human.contains("hub-1: merged · issue #3")
            && human.contains("Can start now: node-1, phone-1."),
        "{human}"
    );
}

#[test]
fn closed_slices_with_merged_prs_or_planned_story_files_are_never_reopened() {
    let map = "# Demo: map\nSentence: \"Demo slices\"\nSize: medium (4 CORE Stories, 3 parts)\n\n## Parts\n| Part | Folder | What it is |\n| --- | --- | --- |\n| unbuilt | prompts/unbuilt | Unbuilt slice |\n| single | prompts/single | Single-PR slice |\n| prmerged | prompts/prmerged | Merged non-code PR |\n\n## Stories\n| Id | Part | Story | Tag |\n| --- | --- | --- | --- |\n| U01 | unbuilt | I want U01. | CORE |\n| S01 | single | I want S01. | CORE |\n| S02 | single | I want S02. | CORE |\n| M01 | prmerged | I want M01. | CORE |\n\n## Journeys\n| Id | Journey | Stories |\n| --- | --- | --- |\n\n## Questions\n| Id | Question | Recommendation | Example | Answer |\n| --- | --- | --- | --- | --- |\n";
    let plan = "# Demo: plan\n\n## Boundaries\n| From | To | What crosses | Contract |\n| --- | --- | --- | --- |\n| unbuilt | single | events | contracts/unbuilt-single.md |\n\n## Runs\n| Run | Part | Slice | Stories | Needs |\n| --- | --- | --- | --- | --- |\n| unbuilt-1 | unbuilt | 1 | U01 | - |\n| single-1 | single | 1 | S01, S02 | - |\n| prmerged-1 | prmerged | 1 | M01 | - |\n";
    let (_t, cwd) = repo_with(&[
        ("product/map.md", map),
        ("product/plan.md", plan),
        ("user_stories/single/S01-login.md", "# S01\n"),
        ("user_stories/single/S02-sync.md", "# S02\n"),
    ]);
    let f = Fake::new(&cwd);
    {
        let mut w = f.w();
        w.repo = "acme/demo".into();
        w.default_branch = "main".into();
        w.actor = Ok(Some("owner".into()));
        w.reopen_opens = false;
        w.issues = vec![
            owner_issue("unbuilt-1", 11, "CLOSED"),
            owner_issue("single-1", 12, "CLOSED"),
            owner_issue("prmerged-1", 13, "CLOSED"),
        ];
        w.events.insert(13, vec![json!({ "event": "cross-referenced", "source": { "issue": { "pull_request": { "html_url": "https://github.com/acme/demo/pull/77" } } } })]);
        w.prs = vec![
            json!({ "number": 77, "url": "https://github.com/acme/demo/pull/77", "state": "MERGED", "isDraft": false,
            "isCrossRepository": false, "headRefName": "feat/prmerged-1", "updatedAt": "2026-11-17T02:00:00Z",
            "body": format!("{}\nMerged without :code workflow marker.", marker("prmerged-1")) }),
        ];
    }
    let states = |s: &Value| -> Vec<String> {
        s["runs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| r["state"].as_str().unwrap().to_string())
            .collect()
    };
    let s = status(&f);
    assert_eq!(
        states(&s),
        [
            "issue closed (0 of 1 pass)",
            "issue ready",
            "PR #77 (merged)"
        ]
    );
    assert_eq!(names(&s["ready"]), ["unbuilt-1"]);
    assert_eq!(names(&next(&f)["ready"]), ["unbuilt-1"]);
    for run in ["single-1", "prmerged-1"] {
        start(&f, run, true);
        assert!(f.w.borrow().reopened.is_empty(), "{run} is not reopened");
    }
    start(&f, "unbuilt-1", true);
    assert_eq!(f.w.borrow().reopened, [11]);
    // A cancelled or failed local record does not hide recovery.
    for terminal in ["cancelled", "failed"] {
        f.w().runs = vec![local(
            json!({ "number": 11, "workflow": "feature", "productMarker": marker("unbuilt-1"), "state": terminal, "baseBranch": "main" }),
        )];
        let s = status(&f);
        assert_eq!(
            run_row(&s, "unbuilt-1")["state"],
            "issue closed (0 of 1 pass)",
            "{terminal}"
        );
        assert_eq!(names(&s["ready"]), ["unbuilt-1"]);
    }
    f.w().runs.clear();
    // Story files only on the base branch still prevent a false reopen.
    git_commit_all(&cwd, "main");
    git(&cwd, &["checkout", "-qb", "clean-wt"]);
    fs::remove_dir_all(cwd.join("user_stories")).unwrap();
    f.w().reopened.clear();
    assert_eq!(run_row(&status(&f), "single-1")["state"], "issue ready");
    start(&f, "single-1", true);
    assert!(f.w.borrow().reopened.is_empty());
}

// ---------- product.formal.test.mjs / product-saved-checks.formal.test.mjs ----------

fn scenario_files(name: &str) -> HashMap<String, String> {
    let raw = fs::read_to_string(repo_root().join("test/runtime").join(name)).unwrap();
    let doc: Value = serde_json::from_str(&raw).unwrap();
    doc["initial_world"]["files"]
        .as_object()
        .unwrap()
        .iter()
        .filter_map(|(k, v)| {
            Some((
                k.strip_prefix("/project/")?.to_string(),
                v["content"].as_str()?.to_string(),
            ))
        })
        .collect()
}

fn saved_checks_fake() -> Fake {
    let f = Fake::new(Path::new("/project"));
    f.w().files = Some(scenario_files("product-saved-checks.json"));
    f.w().actor = Ok(Some("member".into()));
    f
}

fn server_run(name: &str, n: u64, root: &str) -> LocalRunRecord {
    local(
        json!({ "workflow": "feature", "number": n, "productMarker": marker(name), "root": root, "state": "running",
        "stage": { "id": "prompt-story" }, "pr": [], "baseBranch": "alpha" }),
    )
}

// ---------- product-workflow-free-s6.test.mjs ----------

// ---------- product-rules-and-audits-3573.test.mjs ----------

const LEDGER_MAP: &str = "# Equity Ledger: map\nSentence: \"Manage cap table issuances.\"\nSize: medium (5 CORE Stories, 3 parts)\n\n## Parts\n| Part | Folder | What it is |\n|---|---|---|\n| ledger | prompts/ledger | Cap table core domain. |\n| trust | prompts/trust | Audit log and approval checks. |\n| cli | prompts/cli | Command line dispatcher. |\n\n## Stories\n| Id | Part | Story | Tag |\n|---|---|---|---|\n| L01 | ledger | I issue shares. | CORE |\n| L02 | ledger | I view the cap table. | CORE |\n| T01 | trust | I read an immutable audit log. | CORE |\n| T02 | trust | I approve grants with two people. | CORE |\n| C01 | cli | I run a version and status command. | CORE |\n\n## Journeys\n| Id | Journey | Stories |\n|---|---|---|\n| J1 | Admin issues shares via CLI and auditor inspects the event. | L01, T01 |\n\n## Questions\n| Id | Question | Recommendation | Example | Answer |\n|---|---|---|---|---|\n| Q1 | Support CSV export? | Later. | LATER | No. |\n\n";
const LEDGER_RULES: &str = "## Rules to check\n| Id | Owner | Rule | Verified By |\n|---|---|---|---|\n| R01 | ledger | Reject negative share counts with a finite error. | native unit tests |\n| R02 | cli | Support `--json` output on every command. | cli e2e tests |\n| R03 | trust | Record every break-glass emergency access event. | audit tests |\n| R04 | all | Never log raw credentials or private keys. | lint + tests |\n| R05 | * | Keep money and share quantities as exact integers. | native unit tests |\n| R06 | ledger, trust | Enforce legal hold before deletion or export. | compliance tests |\n| R07 | billing | Separate invoice numbering per fiscal year. | - |\n";
const LEDGER_PLAN: &str = "# Equity Ledger: plan\n\n## Boundaries\n| From | To | What crosses | Contract |\n|---|---|---|---|\n| ledger | trust | `trust/audit.record`, `trust/approval.consume` | contracts/trust.md |\n| cli | ledger | `ledger/cap-table.issue` | contracts/ledger.md |\nNever crosses: `cli/direct.bypass` must never bypass `ledger`.\n\n## Prompts\n| Part | Prompt | Kind |\n|---|---|---|\n| ledger | prompts/ledger/cap-table.prompt.md | checkable |\n| trust | prompts/trust/audit.prompt.md | checkable |\n| trust | prompts/trust/approval.prompt.md | checkable |\n| cli | prompts/cli/command.prompt.md | native-only |\n\n## Runs\n| Run | Part | Slice | Stories | Needs | Shared surfaces |\n|---|---|---|---|---|---|\n| trust-1 | trust | 1 | T01, T02 | plan PR | - |\n| ledger-1 | ledger | 1 | L01, L02 | trust-1 | cli |\n| cli-1 | cli | 1 | C01 | plan PR | - |\n| journeys | all | 1 | J1 | trust-1, ledger-1, cli-1 | - |\n";

fn ledger_fake(cwd: &Path) -> Fake {
    let f = Fake::new(cwd);
    f.w().repo = "example/ledger-app".into();
    f.w().default_branch = "main".into();
    f
}

const LEDGER_PROMPTS: &[(&str, &str)] = &[
    ("prompts/ledger/cap-table.prompt.md", "# Cap table\n\nCalls `trust/audit.record` and `trust/approval.consume`.\n\n## Dependencies\nNone.\n"),
    ("prompts/trust/audit.prompt.md", "# Audit\n\nDefines `audit.record`.\n\n## Dependencies\nNone.\n"),
    ("prompts/trust/approval.prompt.md", "# Approval\n\nDefines `approval.consume`.\n\n## Dependencies\nNone.\n"),
    ("prompts/cli/command.prompt.md", "# CLI command\n\nCalls `ledger/cap-table.issue`.\n\n## Dependencies\nNone.\n"),
    ("examples/demo/prompts/unrelated.prompt.md", "# Demo\n\nExample.\n"),
];

// ---------- product-composition.test.mjs ----------

// ---------- product.vectors.test.mjs ----------
