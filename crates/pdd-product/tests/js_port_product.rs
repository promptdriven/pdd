//! Rust ports of the JS product tests (`test/product*.test.mjs`) that guard
//! user-visible `pdd product status|next|start` behavior: issue creation and
//! reuse, issue trust, the product state cache, remote PR progress, saved
//! checks, closed-unbuilt recovery, plan documents and audits.
//!
//! GitHub is never called. A fake `ProductPorts` stands in for `gh`; the
//! native state store and Git are real where a test needs them.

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

/// A fresh copy of `examples/coffee-pickup` (3 parts, 12 CORE Stories, 4 runs).
fn coffee() -> (TempDir, PathBuf) {
    let tmp = tempfile::tempdir().unwrap();
    let cwd = fs::canonicalize(tmp.path()).unwrap().join("repo");
    copy_dir(&repo_root().join("examples/coffee-pickup"), &cwd);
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

#[test]
fn start_refuses_unknown_agent_before_github_and_passes_agents_json_name() {
    let (_t, cwd) = coffee();
    let home = cwd.join(".test-home");
    fs::create_dir_all(home.join(".config/pdd")).unwrap();
    fs::write(
        home.join(".config/pdd/agents.json"),
        json!({ "agents": [{ "name": "Claude (account-a)", "kind": "claude", "command": "/usr/bin/true" }] })
            .to_string(),
    )
    .unwrap();
    let f = Fake::new(&cwd);
    f.w()
        .env
        .insert("HOME".to_string(), home.to_string_lossy().into_owned());
    let refused = product_start(
        &ProductCommandInput {
            agent: "other",
            ..inp(&cwd, "start", Some("phone-1"))
        },
        &f,
    );
    assert_eq!(refused.exit_code, 1);
    for words in [
        "Unknown agent \"other\"",
        "--agent codex",
        "\"Claude (account-a)\"",
    ] {
        assert!(refused.message.contains(words), "{}", refused.message);
    }
    {
        let w = f.w.borrow();
        assert_eq!(
            (w.gh, w.repo_calls, w.creates.len(), w.starts.len()),
            (0, 0, 0, 0)
        );
    }
    let started = product_start(
        &ProductCommandInput {
            agent: "Claude (account-a)",
            ..inp(&cwd, "start", Some("phone-1"))
        },
        &f,
    );
    assert_eq!(started.exit_code, 0, "{}", started.message);
    assert_eq!(f.w.borrow().starts[0].1, "Claude (account-a)");
}

#[test]
fn coffee_example_has_three_parts_twelve_core_stories_and_three_ready_runs() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    let product = read_product(&cwd, &f).unwrap();
    assert_eq!(
        (product.name.as_str(), product.size.as_str()),
        ("Coffee pickup", "medium")
    );
    assert_eq!(
        product.stories.iter().filter(|s| s.tag == "CORE").count(),
        12
    );
    let runs: Vec<&str> = product.runs.iter().map(|r| r.run.as_str()).collect();
    assert_eq!(runs, ["server-1", "phone-1", "barista-1", "journeys"]);
    assert_eq!(
        names(&next(&f)["ready"]),
        ["server-1", "phone-1", "barista-1"]
    );
}

#[test]
fn start_creates_the_issue_once_and_reuses_its_marker() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    let first = start(&f, "phone-1", true);
    let second = start(&f, "phone-1", true);
    assert_eq!(first.exit_code, 0, "{}", first.message);
    assert!(first.created && !second.created);
    assert_eq!(first.issue, second.issue);
    let w = f.w.borrow();
    assert_eq!(w.creates.len(), 1);
    let body = &w.creates[0].2;
    assert!(body.contains("contracts/phone-server.md"));
    assert!(body.contains("P01: I see the menu with prices."));
    assert_eq!(body.matches("pdd-product:").count(), 1);
    assert!(w.starts.is_empty());
}

#[test]
fn start_reuses_an_exact_closed_marker_and_never_creates_on_failed_lookups_or_unknown_runs() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().issues = vec![
        issue("phone-10", 81),
        merge(issue("phone-1", 92), json!({ "state": "CLOSED" })),
    ];
    let cwd2 = cwd.clone();
    let reused = product_start(
        &ProductCommandInput {
            agent: "claude",
            ..inp(&cwd2, "start", Some("phone-1"))
        },
        &f,
    );
    assert_eq!(reused.issue, Some(92), "{}", reused.message);
    assert_eq!(f.w.borrow().starts[0].1, "claude");
    f.w().fail = true;
    assert_eq!(start(&f, "phone-1", false).exit_code, 1);
    let before = f.w.borrow().gh;
    assert_eq!(start(&f, "missing", false).exit_code, 1);
    let w = f.w.borrow();
    assert_eq!(w.gh, before, "an unknown run makes no GitHub call");
    assert!(w.creates.is_empty());
}

fn three_slice_issues(f: &Fake) {
    f.w().issues = ["server-1", "phone-1", "barista-1"]
        .iter()
        .enumerate()
        .map(|(i, r)| issue(r, 81 + i as u64))
        .collect();
}

#[test]
fn needs_are_met_only_by_a_merged_code_pr_not_a_prompt_only_pr() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    three_slice_issues(&f);
    let runs = |with_code: bool| -> Vec<LocalRunRecord> {
        (0..3u64)
            .map(|i| {
                let mut prs = vec![json!({ "number": 20 + i, "stage": "prompt-pr", "branch": format!("branch-{}", 20 + i) })];
                if with_code {
                    prs.push(json!({ "number": 30 + i, "stage": "code", "branch": format!("branch-{}", 30 + i) }));
                }
                local(json!({ "number": 81 + i, "state": "completed", "pr": prs }))
            })
            .collect()
    };
    let branch_pr = |n: u64, body: &str| {
        merge(
            pr(n, "MERGED", body),
            json!({ "headRefName": format!("branch-{n}") }),
        )
    };
    f.w().runs = runs(false);
    f.w().prs = (20..23)
        .map(|n| branch_pr(n, "PR 1 of this run: the prompt, Story and test cases."))
        .collect();
    assert!(names(&next(&f)["ready"]).is_empty());
    f.w().runs = runs(true);
    for n in 30..33 {
        let body = format!("PR 2 of this run: the code.\n<!-- pdd-workflow:run-{n}:code -->");
        f.w().prs.push(branch_pr(n, &body));
    }
    assert_eq!(names(&next(&f)["ready"]), ["journeys"]);
}

#[test]
fn missing_plan_on_base_advises_but_does_not_block_an_explicit_start() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().plan_on_base = false;
    f.w().runs = vec![local(
        json!({ "workflow": "product", "number": 50, "baseBranch": "review-base" }),
    )];
    assert!(names(&next(&f)["ready"]).is_empty());
    assert_eq!(f.w.borrow().base_args.last().unwrap(), "review-base");
    let started = start(&f, "phone-1", false);
    assert_eq!(started.exit_code, 0, "{}", started.message);
    assert!(started
        .message
        .contains("Advice: phone-1 still needs plan PR"));
    assert_eq!(f.w.borrow().starts.len(), 1);
}

#[test]
fn remote_pr_progress_counts_exact_story_ids_and_names_its_pr() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().issues = vec![issue("phone-1", 81)];
    f.w().events.insert(81, vec![xref(61)]);
    f.w().prs = vec![pr(61, "OPEN", &format!("{}\nRuntime check (user_stories/P01-menu.md): ✓ 1 of 1 criteria\nRuntime check (P010-wrong): ✓ 1 of 1 criteria", marker("phone-1")))];
    let s = status(&f);
    assert_eq!(part(&s, "phone")["pass"], 1);
    assert_eq!(run_row(&s, "phone-1")["fromPr"], 61);
    assert!(text(&f, "status").message.contains("from PR #61"));
}

#[test]
fn near_prefix_and_stale_passes_never_count_as_current_passes() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().saved = vec![
        saved_row("P010-unrelated", true, true, 1),
        saved_row("P02-order", true, false, 1),
        saved_row("P03-ready", false, true, 1),
    ];
    assert_eq!(part_counts(&status(&f), "phone"), counts(4, 0, 1));
}

/// product.formal.test.mjs: 4^4 evidence states over the four phone Stories,
/// rotating basename styles, with near-prefix noise on odd states.
#[test]
fn bounded_local_evidence_never_promotes_stale_or_near_prefix_stories() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    let styles: [fn(&str) -> String; 4] = [
        |id| id.to_string(),
        |id| format!("{id}-menu"),
        |id| format!("user_stories/{id}-menu.md"),
        |id| format!("{id}.menu"),
    ];
    for code in 0..256u32 {
        let name = styles[(code % 4) as usize];
        let noise = code % 2 == 1;
        let mut rows = Vec::new();
        let (mut pass, mut stale) = (0u64, 0u64);
        for i in 0..4 {
            let id = format!("P0{}", i + 1);
            let kind = (code / 4u32.pow(i)) % 4; // 0 missing, 1 current pass, 2 stale pass, 3 current failure
            if kind > 0 {
                rows.push(saved_row(&name(&id), kind != 3, kind != 2, 1));
            }
            pass += u64::from(kind == 1);
            stale += u64::from(kind == 2);
            if noise {
                for n in [
                    format!("{id}0-noise"),
                    format!("{}-noise", id.to_lowercase()),
                    format!("X{id}-noise"),
                ] {
                    rows.push(saved_row(&n, true, true, 1));
                }
            }
        }
        f.w().saved = rows;
        let s = status(&f);
        assert_eq!(
            part_counts(&s, "phone"),
            counts(4, pass, stale),
            "code {code}"
        );
        assert_eq!(part_counts(&s, "server"), counts(4, 0, 0));
        let mut slice = s["slices"][0].clone();
        slice.as_object_mut().unwrap().remove("slice");
        assert_eq!(slice, counts(13, pass, stale), "code {code}");
    }
}

#[test]
fn an_oversized_run_warns_without_blocking_issue_preparation() {
    let (_t, cwd) = coffee();
    let ids: Vec<String> = (10..23).map(|i| format!("P{i}")).collect();
    let rows: Vec<String> = ids
        .iter()
        .map(|id| format!("| {id} | phone | I use {id}. | CORE |"))
        .collect();
    let later = "| P09 | phone | I can save a favourite drink. | LATER |";
    edit(
        &cwd.join("product/map.md"),
        later,
        &format!("{later}\n{}", rows.join("\n")),
    );
    edit(
        &cwd.join("product/plan.md"),
        "P01, P02, P03, P04 | plan PR",
        &format!("{} | plan PR", ids.join(", ")),
    );
    let f = Fake::new(&cwd);
    let out = start(&f, "phone-1", true);
    assert_eq!(out.exit_code, 0, "{}", out.message);
    assert!(out.message.contains("Warning: phone-1 has 13 Stories"));
    assert_eq!(f.w.borrow().creates.len(), 1);
}

#[test]
fn small_map_only_start_hands_off_map_and_folder_without_contracts() {
    let (_t, cwd) = coffee();
    fs::write(cwd.join("product/map.md"), tips_map()).unwrap();
    fs::remove_file(cwd.join("product/plan.md")).unwrap();
    fs::remove_dir_all(cwd.join("contracts")).unwrap();
    let f = Fake::new(&cwd);
    let out = start(&f, "tips", true);
    assert_eq!(out.exit_code, 0, "{}", out.message);
    let w = f.w.borrow();
    let body = &w.creates[0].2;
    assert!(body.contains("product/map.md") && body.contains("prompts/tips"));
    assert!(!body.contains("contracts/"), "{body}");
    assert!(w.starts.is_empty());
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

#[test]
fn missing_required_table_columns_fail_before_any_github_call() {
    for (file, section, column) in [
        ("map", "Parts", "Folder"),
        ("map", "Stories", "Story"),
        ("map", "Stories", "Tag"),
        ("map", "Journeys", "Journey"),
        ("map", "Questions", "Answer"),
        ("plan", "Runs", "Needs"),
        ("plan", "Boundaries", "Contract"),
    ] {
        let (_t, cwd) = coffee();
        let path = cwd.join(format!("product/{file}.md"));
        fs::write(
            &path,
            drop_column(&fs::read_to_string(&path).unwrap(), section, column),
        )
        .unwrap();
        let f = Fake::new(&cwd);
        let err = read_product(&cwd, &f).unwrap_err();
        assert!(
            err.contains(&format!("product/{file}.md")) && err.contains(column),
            "{section}/{column}: {err}"
        );
        let out = start(&f, "phone-1", true);
        assert_ne!(out.exit_code, 0);
        let w = f.w.borrow();
        assert_eq!((w.creates.len(), w.gh), (0, 0), "{section}/{column}");
    }
}

#[test]
fn escaped_pipes_stay_in_story_cells_and_reach_the_issue_body() {
    for (cell, story) in [
        (r"I run x \| y.", "I run x | y."),
        (r"I see \|", "I see |"),
        (r"I compare x \| y \| z.", "I compare x | y | z."),
        (r"I keep C:\tmp and x \| y.", r"I keep C:\tmp and x | y."),
    ] {
        let (_t, cwd) = coffee();
        fs::write(
            cwd.join("product/map.md"),
            tips_map().replace("I enter a bill.", cell),
        )
        .unwrap();
        fs::remove_file(cwd.join("product/plan.md")).unwrap();
        let f = Fake::new(&cwd);
        let product = read_product(&cwd, &f).unwrap();
        assert_eq!(product.stories[0].story, story);
        assert_eq!(product.stories[0].tag, "CORE");
        assert_eq!(product.runs[0].stories, ["T01", "T02", "T03", "T04"]);
        assert_eq!(start(&f, "tips", true).exit_code, 0);
        assert!(f.w.borrow().creates[0].2.contains(&format!("T01: {story}")));
    }
}

#[test]
fn created_issue_carries_the_planned_handoff_and_starts_once() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().runs = vec![local(
        json!({ "workflow": "product", "number": 50, "baseBranch": "alpha" }),
    )];
    let out = product_start(
        &ProductCommandInput {
            agent: "claude",
            ..inp(&cwd, "start", Some("barista-1"))
        },
        &f,
    );
    assert_eq!(out.exit_code, 0, "{}", out.message);
    assert_eq!(
        (out.issue, out.created, out.started),
        (Some(201), true, true)
    );
    let w = f.w.borrow();
    assert_eq!(w.creates.len(), 1);
    let (repo, title, body) = &w.creates[0];
    assert_eq!(repo, "example/coffee");
    for id in ["barista-1", "B01", "B02", "B03", "B04"] {
        assert!(title.contains(id), "{title}");
    }
    for value in [
        "Part of #50",
        "prompts/barista",
        "contracts/server-barista.md",
        "contracts/world.md",
        &marker("barista-1"),
    ] {
        assert!(body.contains(value), "{value}: {body}");
    }
    assert_eq!(w.starts, [(201, "claude".to_string(), None, None)]);
}

#[test]
fn unconfirmed_issue_creation_never_starts_or_retries() {
    for reply in [
        "",
        "https://github.com/other/coffee/issues/82",
        "not-an-issue",
    ] {
        let (_t, cwd) = coffee();
        let f = Fake::new(&cwd);
        f.w().create_reply = Some(Ok(reply.to_string()));
        let out = start(&f, "barista-1", false);
        assert_ne!(out.exit_code, 0, "{reply}");
        assert!(!out.started);
        let w = f.w.borrow();
        assert_eq!((w.creates.len(), w.starts.len()), (1, 0), "{reply}");
    }
}

#[test]
fn ready_guidance_offers_parallel_or_in_order_work_and_keeps_the_small_path() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    let parallel = "These can run in parallel, or one person can start them in order.";
    assert_eq!(next(&f)["guidance"], parallel);
    assert!(text(&f, "next").message.contains(parallel));
    f.w().issues = vec![issue("server-1", 81), issue("phone-1", 82)];
    f.w().clock += 60_000; // the earlier search is now too old to reuse
    assert_eq!(next(&f)["guidance"], "");
    fs::write(cwd.join("product/map.md"), tips_map()).unwrap();
    fs::remove_file(cwd.join("product/plan.md")).unwrap();
    f.w().issues.clear();
    f.w().state = None;
    assert_eq!(next(&f)["guidance"], "run one feature run");
}

#[test]
fn newest_source_compatible_receipt_wins_across_runs() {
    for latest_pass in [true, false] {
        let (_t, cwd) = coffee();
        let (_o, other) = coffee();
        for dir in [&cwd, &other] {
            git(dir, &["init", "-q"]);
            git(dir, &["add", "."]);
        }
        let receipt = |root: &Path, at: i64, pass: bool, n: u64| {
            local(
                json!({ "number": n, "root": root.to_string_lossy(), "state": "running", "pr": [],
                "evidence": [{ "at": at, "source": { "kind": "git-content-v1", "sha256": source_fingerprint(root).unwrap() },
                    "summary": format!("Runtime check (P01-menu): {}", if pass { "✓" } else { "✗" }) }] }),
            )
        };
        let f = Fake::new(&cwd);
        f.w().issues = vec![issue("phone-1", 81), issue("barista-1", 82)];
        f.w().runs = vec![
            receipt(&cwd, 20, latest_pass, 81),
            receipt(&other, 10, !latest_pass, 82),
        ];
        let expected = counts(4, u64::from(latest_pass), 0);
        assert_eq!(part_counts(&status(&f), "phone"), expected);
        // Swap the plan's run order: the newest receipt still decides.
        let plan_path = cwd.join("product/plan.md");
        let plan = fs::read_to_string(&plan_path).unwrap();
        let phone = plan
            .lines()
            .find(|l| l.starts_with("| phone-1 |"))
            .unwrap()
            .to_string();
        let barista = plan
            .lines()
            .find(|l| l.starts_with("| barista-1 |"))
            .unwrap()
            .to_string();
        fs::write(
            &plan_path,
            plan.replace(&phone, "__swap__")
                .replace(&barista, &phone)
                .replace("__swap__", &barista),
        )
        .unwrap();
        f.w().runs[0] = receipt(&cwd, 20, latest_pass, 81);
        assert_eq!(part_counts(&status(&f), "phone"), expected);
    }
}

#[test]
fn remote_progress_uses_pr_receipt_time_across_runs_and_keeps_each_pr_label() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    f.w().issues = vec![issue("phone-1", 81), issue("barista-1", 82)];
    f.w().prs = vec![
        merge(
            pr(
                61,
                "OPEN",
                &format!(
                    "{}\nRuntime check (P01-menu): ✓ 1 of 1 criteria",
                    marker("phone-1")
                ),
            ),
            json!({ "updatedAt": "2026-10-30T00:00:20Z" }),
        ),
        merge(
            pr(
                62,
                "OPEN",
                &format!(
                    "{}\nRuntime check (P01-menu): ✗ 0 of 1 criteria",
                    marker("barista-1")
                ),
            ),
            json!({ "updatedAt": "2026-10-30T00:00:10Z" }),
        ),
    ];
    f.w().events.insert(81, vec![xref(61)]);
    f.w().events.insert(82, vec![xref(62)]);
    let s = status(&f);
    assert_eq!(part_counts(&s, "phone"), counts(4, 1, 0));
    assert_eq!(run_row(&s, "phone-1")["fromPr"], 61);
    assert_eq!(run_row(&s, "barista-1")["fromPr"], 62);
}

#[test]
fn through_prompt_pr_unlocks_needs_on_merged_prompt_prs_without_weakening_code_default() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    three_slice_issues(&f);
    f.w().runs = vec![local(
        json!({ "number": 81, "state": "completed", "pr": [{ "number": 20, "stage": "prompt-pr", "branch": "branch-20" }] }),
    )];
    f.w().prs = vec![
        merge(
            pr(
                20,
                "MERGED",
                "PR 1 of this run: the prompt, Story and test cases.",
            ),
            json!({ "headRefName": "branch-20" }),
        ),
        pr(
            21,
            "MERGED",
            &format!(
                "{}\n<!-- pdd-workflow:run-21:prompt-pr -->",
                marker("phone-1")
            ),
        ),
        pr(
            22,
            "MERGED",
            &format!(
                "{}\n<!-- pdd-workflow:run-22:prompt -->",
                marker("barista-1")
            ),
        ),
    ];
    for (i, n) in [(81u64, 20u64), (82, 21), (83, 22)] {
        f.w().events.insert(i, vec![xref(n)]);
    }
    assert!(
        names(&next(&f)["ready"]).is_empty(),
        "code is the default target"
    );
    assert_eq!(run_row(&status(&f), "phone-1")["state"], "PR #21 (merged)");
    let explicit = next_through(&f, "prompt-pr");
    assert_eq!(names(&explicit["ready"]), ["journeys"]);
    assert!(explicit["waiting"].as_array().unwrap().is_empty());
    let s = status_through(&f, "prompt-pr");
    for run in ["server-1", "phone-1", "barista-1"] {
        assert_eq!(run_row(&s, run)["state"], "merged", "{run}");
    }
    let cli = run_product(
        &ProductCommandInput {
            through: Some("prompt-pr"),
            ..inp(&cwd, "next", None)
        },
        &f,
    );
    assert_eq!(cli.exit_code, 0);
    assert!(
        cli.message
            .contains("pdd product start journeys --through prompt-pr"),
        "{}",
        cli.message
    );
    // An OPEN prompt PR, or a merged PR with only prose, does not satisfy Needs; a merged code PR does.
    for (state, body, ready) in [
        ("OPEN", "<!-- pdd-workflow:run-21:prompt-pr -->", false),
        (
            "MERGED",
            "PR 1 of this run: the prompt, Story and test cases.",
            false,
        ),
        ("MERGED", "<!-- pdd-workflow:run-21:code -->", true),
    ] {
        f.w().prs[1] = pr(21, state, &format!("{}\n{body}", marker("phone-1")));
        assert_eq!(
            !names(&next_through(&f, "prompt-pr")["ready"]).is_empty(),
            ready,
            "{state} {body}"
        );
    }
    f.w().prs[1] = pr(
        21,
        "MERGED",
        &format!(
            "{}\n<!-- pdd-workflow:run-21:prompt-pr -->",
            marker("phone-1")
        ),
    );
    // Plan-level Through: prompt-pr is the default; --through code overrides it.
    let plan_path = cwd.join("product/plan.md");
    let base_plan = fs::read_to_string(&plan_path).unwrap();
    fs::write(
        &plan_path,
        base_plan.replace(
            "# Coffee pickup: plan",
            "# Coffee pickup: plan\nThrough: `prompt-pr` (Prompt Space rollout)",
        ),
    )
    .unwrap();
    assert_eq!(
        read_product(&cwd, &f).unwrap().through.as_deref(),
        Some("prompt-pr")
    );
    assert_eq!(names(&next(&f)["ready"]), ["journeys"]);
    assert!(names(&next_through(&f, "code")["ready"]).is_empty());
    fs::write(
        &plan_path,
        format!("{base_plan}\n## Notes\nThrough: prompt-pr\n"),
    )
    .unwrap();
    assert_eq!(
        read_product(&cwd, &f).unwrap().through,
        None,
        "Through: outside the preamble is ignored"
    );
    for bad in [
        "Through: bogus",
        "Through:",
        "Through: prompt-pr\nThrough: code",
    ] {
        fs::write(
            &plan_path,
            base_plan.replace(
                "# Coffee pickup: plan",
                &format!("# Coffee pickup: plan\n{bad}"),
            ),
        )
        .unwrap();
        assert!(
            read_product(&cwd, &f)
                .unwrap_err()
                .contains("product/plan.md"),
            "{bad}"
        );
    }
}

#[test]
fn start_forwards_through_and_base_and_refuses_bad_values_before_github() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    let go = |run: &str, through: Option<&str>, base: Option<&str>| {
        product_start(
            &ProductCommandInput {
                through,
                base,
                ..inp(&cwd, "start", Some(run))
            },
            &f,
        )
    };
    let out = go("phone-1", Some("prompt-pr"), Some("release/v1"));
    assert_eq!(out.exit_code, 0, "{}", out.message);
    assert_eq!(f.w.borrow().base_args.last().unwrap(), "release/v1");
    assert_eq!(
        f.w.borrow().starts[0],
        (
            201,
            "codex".to_string(),
            Some("prompt-pr".to_string()),
            Some("release/v1".to_string())
        )
    );
    let plan_path = cwd.join("product/plan.md");
    let plan = fs::read_to_string(&plan_path).unwrap();
    fs::write(
        &plan_path,
        plan.replace(
            "# Coffee pickup: plan",
            "# Coffee pickup: plan\nThrough: prompt-pr",
        ),
    )
    .unwrap();
    assert_eq!(go("server-1", None, None).exit_code, 0);
    assert_eq!(
        f.w.borrow().starts[1].2.as_deref(),
        Some("prompt-pr"),
        "plan Through is forwarded"
    );
    assert_eq!(go("barista-1", Some("code"), None).exit_code, 0);
    assert_eq!(
        f.w.borrow().starts[2].2.as_deref(),
        Some("code"),
        "--through overrides the plan"
    );
    fs::write(
        &plan_path,
        plan.replace(
            "# Coffee pickup: plan",
            "# Coffee pickup: plan\nThrough: code",
        ),
    )
    .unwrap();
    assert_eq!(go("server-1", None, None).exit_code, 0);
    assert_eq!(
        f.w.borrow().starts[3].2,
        None,
        "Through: code is the default and is not forwarded"
    );

    let (_t2, cwd2) = coffee();
    let f2 = Fake::new(&cwd2);
    let bad_bases = [
        "",
        "HEAD",
        "@",
        "--evil",
        "refs/heads/main",
        "bad branch",
        "main~1",
        "main^0",
        "main..HEAD",
        "../heads/x",
        "a//b",
        "foo.lock",
        "foo@{0}",
        "foo:bar",
        "foo?bar",
        "foo*bar",
        "foo[0]",
        "foo\\bar",
        ".hidden",
        "foo.",
        "foo/",
        "bad\u{1}name",
    ];
    let mut cases: Vec<(Option<&str>, Option<&str>)> = vec![(Some("bogus"), None)];
    cases.extend(bad_bases.iter().map(|b| (None, Some(*b))));
    for (through, base) in cases {
        let out = product_start(
            &ProductCommandInput {
                through,
                base,
                ..inp(&cwd2, "start", Some("phone-1"))
            },
            &f2,
        );
        assert_eq!(out.exit_code, 1, "{through:?} {base:?}");
        let w = f2.w.borrow();
        assert_eq!(
            (w.gh, w.repo_calls, w.starts.len()),
            (0, 0, 0),
            "{through:?} {base:?}"
        );
    }
}

#[test]
fn missing_map_gives_single_app_guidance_and_status_aligns_columns() {
    let empty = tempfile::tempdir().unwrap();
    let f = Fake::new(empty.path());
    for command in ["status", "next", "start"] {
        let out = run_product(&inp(empty.path(), command, Some("app-1")), &f);
        assert_eq!(out.exit_code, 1, "{command}");
        assert!(
            out.message.contains("product/map.md")
                && out.message.contains("Use pdd status instead"),
            "{command}: {}",
            out.message
        );
    }
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    let clean = text(&f, "status");
    assert_eq!(clean.exit_code, 0);
    assert!(!clean.message.contains("Stale = passed on older files"));
    let lines: Vec<&str> = clean.message.lines().collect();
    let header = lines
        .iter()
        .position(|l| l.starts_with("Part") && l.contains("Stories pass"))
        .unwrap();
    let col = lines[header].find("Stories pass").unwrap();
    assert_eq!(lines[header + 1].find("0 of 4"), Some(col));
    assert_eq!(lines[header + 4].find("0 of 1"), Some(col), "journeys row");
    f.w().saved = vec![saved_row("P02-order", true, false, 1)];
    assert!(text(&f, "status")
        .message
        .contains("Stale = passed on older files; a contract or prompt changed since."));
}

// ---------- product-last-fixes.test.mjs ----------

#[test]
fn a_delayed_search_keeps_the_newer_cache_and_a_future_cache_is_replaced() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    saved_state(&f, json!([]), None);
    // Another command commits a newer complete search while this one is searching.
    f.w().search_hook = Some(Box::new(|w: &mut World| {
        let mut state: Value = serde_json::from_str(w.state.as_deref().unwrap()).unwrap();
        state["search"] = json!({ "at": 100_001, "items": [] });
        w.state = Some(state.to_string());
        w.clock = 100_001;
    }));
    status(&f);
    assert_eq!(f.state()["search"], json!({ "at": 100_001, "items": [] }));

    let (_t2, cwd2) = coffee();
    let f2 = Fake::new(&cwd2);
    saved_state(
        &f2,
        json!([]),
        Some(json!({ "at": 900_000, "items": [issue("phone-1", 80)] })),
    );
    f2.w().clock = 100_001;
    status(&f2);
    assert_eq!(f2.state()["search"], json!({ "at": 100_001, "items": [] }));
    assert_eq!(f2.w.borrow().searches.len(), 1);
}

#[test]
fn a_saved_issue_failure_isolates_only_its_own_run() {
    for mode in [
        "404",
        "wrong-marker",
        "untrusted",
        "transport",
        "malformed",
        "actor-unavailable",
    ] {
        let (_t, cwd) = coffee();
        let f = Fake::new(&cwd);
        saved_state(&f, json!([{ "run": "phone-1", "issue": 80 }]), None);
        let m = mode.to_string();
        f.w().issue_hook = Some(Box::new(move |n, _w| {
            (n == 80).then(|| match m.as_str() {
                "404" => Ok(IssueLookupByNumber::HttpError {
                    status: 404,
                    message: "Not Found".into(),
                }),
                "wrong-marker" => Ok(IssueLookupByNumber::Found(record(&issue("server-1", 80)))),
                "transport" => Err("HTTP 404 in an unstructured transport message".into()),
                "malformed" => Err("GitHub returned a malformed issue".into()),
                _ => Ok(IssueLookupByNumber::Found(record(&outsider(issue(
                    "phone-1", 80,
                ))))),
            })
        }));
        if mode == "actor-unavailable" {
            f.w().actor = Err("account unavailable".into());
        }
        // Workflow evidence of an unverified link must not count, not even as stale.
        f.w().runs = vec![local(
            json!({ "workflow": "feature", "number": 80, "productMarker": marker("phone-1"),
            "state": "completed", "evidence": [{ "at": 1, "summary": "Runtime check (P01-menu): ✓" }] }),
        )];
        let out = run_product(
            &ProductCommandInput {
                json: true,
                ..inp(&cwd, "status", None)
            },
            &f,
        );
        assert_eq!(out.exit_code, 0, "{mode}: {}", out.message);
        let s: Value = serde_json::from_str(&out.message).unwrap();
        assert_eq!(run_row(&s, "phone-1")["state"], "unverified", "{mode}");
        assert_eq!(part_counts(&s, "phone"), counts(4, 0, 0), "{mode}");
        assert!(!names(&s["ready"]).contains(&"phone-1".to_string()));
        assert!(warnings(&s).contains("pdd product start phone-1"), "{mode}");
        assert_eq!(text(&f, "next").exit_code, 0);
        assert_eq!(start(&f, "server-1", true).exit_code, 0, "{mode}");
        let target = start(&f, "phone-1", true);
        let confirmed = ["404", "wrong-marker", "untrusted"].contains(&mode);
        assert_eq!(
            target.exit_code,
            if confirmed { 0 } else { 1 },
            "{mode}: {}",
            target.message
        );
        assert_eq!(
            f.w.borrow().creates.len(),
            if confirmed { 2 } else { 1 },
            "{mode}"
        );
        assert_eq!(
            f.binding("phone-1"),
            if confirmed { target.issue } else { Some(80) },
            "{mode}"
        );
    }
}

#[test]
fn a_stale_cached_issue_cannot_abort_unrelated_status_or_start() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    saved_state(
        &f,
        json!([]),
        Some(json!({ "at": 100_000, "items": [issue("phone-1", 80)] })),
    );
    f.w().clock = 100_001;
    let out = run_product(
        &ProductCommandInput {
            json: true,
            ..inp(&cwd, "status", None)
        },
        &f,
    );
    assert_eq!(out.exit_code, 0, "{}", out.message);
    let s: Value = serde_json::from_str(&out.message).unwrap();
    assert_eq!(run_row(&s, "phone-1")["state"], "unverified");
    assert_eq!(start(&f, "server-1", true).exit_code, 0);
}

#[test]
fn a_concurrently_deleted_dead_binding_stays_deleted_and_a_replaced_one_survives() {
    // Another command deletes phone-1's dead link while this start creates server-1's issue.
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    saved_state(&f, json!([{ "run": "phone-1", "issue": 80 }]), None);
    f.w().issues = vec![issue("phone-1", 80)];
    f.w().create_hook = Some(Box::new(|w: &mut World| {
        let mut state: Value = serde_json::from_str(w.state.as_deref().unwrap()).unwrap();
        state["bindings"] = json!([]);
        w.state = Some(state.to_string());
    }));
    let started = start(&f, "server-1", true);
    assert_eq!(started.exit_code, 0, "{}", started.message);
    assert_eq!(f.binding("phone-1"), None);
    assert_eq!(f.binding("server-1"), started.issue);

    // Discarding observed dead issue 80 keeps issue 81 that another command saved meanwhile.
    let (_t2, cwd2) = coffee();
    let f2 = Fake::new(&cwd2);
    saved_state(&f2, json!([{ "run": "phone-1", "issue": 80 }]), None);
    f2.w().issue_hook = Some(Box::new(|n, w: &mut World| {
        if n != 80 {
            return Some(Ok(IssueLookupByNumber::Found(record(&issue(
                "phone-1", 81,
            )))));
        }
        let mut state: Value = serde_json::from_str(w.state.as_deref().unwrap()).unwrap();
        state["bindings"] = json!([{ "run": "phone-1", "issue": 81 }]);
        w.state = Some(state.to_string());
        Some(Ok(IssueLookupByNumber::HttpError {
            status: 404,
            message: "Not Found".into(),
        }))
    }));
    assert_eq!(text(&f2, "status").exit_code, 0);
    assert_eq!(f2.binding("phone-1"), Some(81));
}

#[test]
fn a_valid_selected_link_clears_only_the_repaired_runs_advice() {
    for mode in ["untrusted", "dead", "unknown"] {
        let (_t, cwd) = coffee();
        let f = Fake::new(&cwd);
        saved_state(&f, json!([{ "run": "phone-1", "issue": 81 }]), None);
        f.w().runs = ["phone-1", "server-1"]
            .iter()
            .map(|r| local(json!({ "workflow": "feature", "number": if *r == "phone-1" { 80 } else { 90 }, "productMarker": marker(r), "state": "completed" })))
            .collect();
        let m = mode.to_string();
        f.w().issue_hook = Some(Box::new(move |n, _w| {
            Some(Ok(match (n, m.as_str()) {
                (81, _) => IssueLookupByNumber::Found(record(&issue("phone-1", 81))),
                (_, "dead") => IssueLookupByNumber::HttpError {
                    status: 404,
                    message: "Not Found".into(),
                },
                (_, "unknown") => IssueLookupByNumber::HttpError {
                    status: 503,
                    message: "Unavailable".into(),
                },
                _ => IssueLookupByNumber::Found(record(&outsider(issue(
                    if n == 80 { "phone-1" } else { "server-1" },
                    n,
                )))),
            }))
        }));
        for result in [status(&f), next(&f)] {
            let w = warnings(&result);
            assert!(
                w.contains("Issue #80") && w.contains("unverified"),
                "{mode}: {w}"
            );
            assert!(
                !w.contains("pdd product start phone-1 to link it again"),
                "{mode}: {w}"
            );
            assert!(
                w.contains("pdd product start server-1 to link it again"),
                "{mode}: {w}"
            );
        }
        assert_eq!(run_row(&status(&f), "phone-1")["issue"], 81);
    }
}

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

#[test]
fn bounded_sequential_starts_respect_exact_markers_and_no_run() {
    for existing in ["none", "open", "closed", "near", "later"] {
        for no_run in [false, true] {
            for agent in ["codex", "claude"] {
                let f = Fake::new(Path::new("/project"));
                f.w().files = Some(scenario_files("product-status.json"));
                if existing == "near" || existing == "later" {
                    f.w().issues.push(issue("phone-10", 80));
                }
                if ["open", "closed", "later"].contains(&existing) {
                    let state = if existing == "closed" {
                        "CLOSED"
                    } else {
                        "OPEN"
                    };
                    f.w()
                        .issues
                        .push(merge(issue("phone-1", 81), json!({ "state": state })));
                }
                let go = |run: &str| {
                    product_start(
                        &ProductCommandInput {
                            no_run,
                            agent,
                            ..inp(Path::new("/project"), "start", Some(run))
                        },
                        &f,
                    )
                };
                let (first, second) = (go("phone-1"), go("phone-1"));
                let label = format!("{existing}/{no_run}/{agent}");
                assert_eq!(
                    (first.exit_code, second.exit_code),
                    (0, 0),
                    "{label}: {}",
                    first.message
                );
                assert_eq!(second.issue, first.issue, "{label}");
                assert!(!second.created);
                assert_eq!(
                    (first.started, second.started),
                    (!no_run, !no_run),
                    "{label}"
                );
                {
                    let w = f.w.borrow();
                    assert_eq!(
                        w.creates.len(),
                        usize::from(existing == "none" || existing == "near"),
                        "{label}"
                    );
                    assert_eq!(w.starts.len(), if no_run { 0 } else { 2 });
                    assert!(w
                        .starts
                        .iter()
                        .all(|s| Some(s.0) == first.issue && s.1 == agent));
                }
                let (creates, starts) = (f.w.borrow().creates.len(), f.w.borrow().starts.len());
                let unknown = go("unknown-run");
                assert!(unknown.exit_code != 0 && !unknown.started);
                assert_eq!(
                    (f.w.borrow().creates.len(), f.w.borrow().starts.len()),
                    (creates, starts)
                );
            }
        }
    }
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

#[test]
fn standalone_saved_progress_neither_completes_a_run_nor_supplies_needs() {
    for link in ["absent", "verified", "unverified"] {
        let f = saved_checks_fake();
        if link != "absent" {
            f.w().issues = vec![issue("server-1", 81)];
            f.w().runs = vec![server_run("server-1", 81, "/server-worktree")];
        }
        if link == "unverified" {
            f.w().issue_hook = Some(Box::new(|_, _| {
                Some(Ok(IssueLookupByNumber::Found(record(&issue(
                    "other-run",
                    81,
                )))))
            }));
        }
        f.w().saved = ["S01", "S02", "S03", "S04", "S010"]
            .iter()
            .map(|id| saved_row(&format!("user_stories/server/{id}-check.md"), true, true, 2))
            .collect();
        let s = status(&f);
        assert_eq!(part_counts(&s, "server"), counts(4, 4, 0), "{link}");
        let want = match link {
            "absent" => "planned",
            "verified" => "running (step: prompt-story)",
            _ => "unverified",
        };
        assert_eq!(run_row(&s, "server-1")["state"], want, "{link}");
        assert!(!names(&s["ready"]).contains(&"journeys".to_string()));
        let n = next(&f);
        let journeys = n["waiting"]
            .as_array()
            .unwrap()
            .iter()
            .find(|w| w["run"] == "journeys")
            .unwrap()
            .clone();
        assert_eq!(
            names(&journeys["needs"]),
            ["server-1", "phone-1", "barista-1"],
            "{link}"
        );
        let w = f.w.borrow();
        assert!(w.starts.is_empty() && w.creates.is_empty());
    }
}

/// All ordered pairs of optional S01/S010 rows (current or not; pass,
/// failure or unknown) at times 1 < 2: the decisive row is the newest current
/// row, else the newest older row; only S01 rows count, and only once.
#[test]
fn bounded_saved_evidence_pairs_obey_identity_precedence_and_one_count_rules() {
    let mut domain: Vec<Option<(&str, bool, &str)>> = vec![None];
    for id in ["S01", "S010"] {
        for current in [false, true] {
            for verdict in ["pass", "failure", "unknown"] {
                domain.push(Some((id, current, verdict)));
            }
        }
    }
    let f = saved_checks_fake();
    f.w().issues = vec![issue("server-1", 81)];
    f.w().runs = vec![server_run("server-1", 81, "/server-worktree")];
    let mut cases = 0;
    for first in &domain {
        for second in &domain {
            for reverse in [false, true] {
                let obs = [first.map(|o| (o, 1i64)), second.map(|o| (o, 2i64))];
                let mut rows: Vec<SavedStoryEvidenceRow> = obs
                    .iter()
                    .flatten()
                    .map(|((id, current, verdict), at)| {
                        saved_row(
                            &format!("user_stories/server/{id}-check.md"),
                            *verdict == "pass",
                            *current,
                            *at,
                        )
                    })
                    .collect();
                if reverse {
                    rows.reverse();
                }
                f.w().saved = rows;
                let matches: Vec<_> = obs
                    .iter()
                    .flatten()
                    .filter(|((id, _, _), _)| *id == "S01")
                    .collect();
                let decisive = matches.iter().find(|(c, at)| {
                    !matches
                        .iter()
                        .any(|(o, oat)| (o.1 && !c.1) || (o.1 == c.1 && oat > at))
                });
                let pass = u64::from(decisive.is_some_and(|(c, _)| c.1 && c.2 == "pass"));
                let stale = u64::from(decisive.is_some_and(|(c, _)| !c.1 && c.2 == "pass"));
                let s = status(&f);
                assert_eq!(
                    part_counts(&s, "server"),
                    counts(4, pass, stale),
                    "{obs:?} reverse={reverse}"
                );
                assert_eq!(
                    run_row(&s, "server-1")["state"],
                    "running (step: prompt-story)"
                );
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 338);
}

#[test]
fn merged_comparisons_scope_saved_evidence_to_the_base_and_their_planned_run() {
    for base in [Some("/base"), None] {
        let f = saved_checks_fake();
        {
            let mut w = f.w();
            w.issues = vec![issue("server-1", 81), issue("phone-1", 82)];
            let mut server = server_run("server-1", 81, "/server-worktree");
            server.prs = vec![LocalSavedPr {
                number: 30,
                stage: Some("code".into()),
                branch: Some("server-code".into()),
            }];
            w.runs = vec![server, server_run("phone-1", 82, "/phone-worktree")];
            w.events.insert(81, vec![xref(30)]);
            w.prs = vec![merge(
                code_pr("server-1", 30),
                json!({ "headRefName": "server-code" }),
            )];
            w.view = Some(BaseSourceView {
                root: base.map(PathBuf::from),
                handle: base.map(|_| "owned-base-view".to_string()),
            });
            w.saved_by_comparison = Some(Box::new(|root, comp| {
                if root != Path::new("/project") {
                    return Vec::new();
                }
                let own_files = comp == Some(Path::new("/project"));
                vec![
                    saved_row("user_stories/server/S01-check.md", true, own_files, 1),
                    saved_row("user_stories/phone/P01-check.md", true, true, 1),
                ]
            }));
        }
        let s = status(&f);
        assert_eq!(part_counts(&s, "server"), counts(4, 0, 1), "{base:?}");
        assert_eq!(part_counts(&s, "phone"), counts(4, 1, 0), "{base:?}");
        assert_eq!(run_row(&s, "server-1")["state"], "merged");
        let w = f.w.borrow();
        for root in ["/project", "/server-worktree"] {
            assert!(
                w.saved_calls
                    .iter()
                    .any(|(r, c)| r == Path::new(root) && c.as_deref() == base.map(Path::new)),
                "{root} compares with {base:?}"
            );
        }
        assert_eq!(
            w.closed,
            if base.is_some() {
                vec!["owned-base-view".to_string()]
            } else {
                vec![]
            }
        );
    }
}

// ---------- product-workflow-free-s6.test.mjs ----------

#[test]
fn workflow_free_start_prints_the_pdd_handoff_with_wave_and_pinned_base() {
    let (_t, cwd) = coffee();
    edit(
        &cwd.join("product/plan.md"),
        "# Coffee pickup: plan",
        "# Coffee pickup: plan\nBase: release/v2\nIssue: #42",
    );
    let f = Fake::new(&cwd);
    let sha = "1234567890abcdef1234567890abcdef12345678";
    {
        let mut w = f.w();
        w.with_start = false;
        w.default_branch = "main".into();
        w.base_sha = Some(sha.into());
    }
    let product = read_product(&cwd, &f).unwrap();
    assert_eq!(
        (product.base.as_deref(), product.issue),
        (Some("release/v2"), Some(42))
    );
    let out = start(&f, "phone-1", false);
    assert_eq!(
        (
            out.exit_code,
            out.created,
            out.started,
            out.handoff.as_deref()
        ),
        (0, true, false, Some("/pdd")),
        "{}",
        out.message
    );
    assert_eq!(f.w.borrow().base_args.last().unwrap(), "release/v2");
    for words in [
        "Wave 1",
        "release/v2 @ 1234567",
        "/pdd for issue #201",
        "pdd autopilot tick --issue 201",
    ] {
        assert!(out.message.contains(words), "{words}: {}", out.message);
    }
    assert!(f.w.borrow().creates[0]
        .2
        .starts_with("Part of #42 (product)."));
    let s = status(&f);
    assert_eq!(
        (s["base"].as_str(), s["baseSha"].as_str()),
        (Some("release/v2"), Some(sha))
    );
    assert_eq!(
        s["waves"],
        json!([{ "wave": 1, "runs": ["server-1", "phone-1", "barista-1"] }, { "wave": 2, "runs": ["journeys"] }])
    );
    let msg = text(&f, "next").message;
    assert!(
        msg.contains("Wave 1: server-1, phone-1, barista-1.") && msg.contains("Wave 2: journeys."),
        "{msg}"
    );
}

#[test]
fn native_base_sha_prefers_origin_over_a_local_branch_that_is_ahead() {
    let (_t, cwd) = coffee();
    git_commit_all(&cwd, "release/v2");
    let head = git(&cwd, &["rev-parse", "HEAD"]);
    fs::write(cwd.join("local-only.txt"), "local").unwrap();
    git(&cwd, &["add", "local-only.txt"]);
    git(&cwd, &["commit", "-qm", "local ahead"]);
    let ports = NativeProductPorts::new(std::env::vars().collect());
    let local_head = git(&cwd, &["rev-parse", "HEAD"]);
    assert_eq!(
        ports.resolve_base_sha(&cwd, "release/v2").unwrap(),
        Some(local_head)
    );
    git(
        &cwd,
        &["update-ref", "refs/remotes/origin/release/v2", &head],
    );
    assert_eq!(
        ports.resolve_base_sha(&cwd, "release/v2").unwrap(),
        Some(head)
    );
}

#[test]
fn single_part_issues_use_contract_fakes_while_journey_issues_require_real_parts() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    assert_eq!(start(&f, "phone-1", true).exit_code, 0);
    assert_eq!(start(&f, "journeys", true).exit_code, 0);
    let w = f.w.borrow();
    assert!(w.creates[0].2.contains(
        "Other parts are fakes from their contracts. Do not change contracts/ in this run."
    ));
    let journey = &w.creates[1].2;
    assert!(!journey.contains("Other parts are fakes"));
    for words in [
        "real unmocked cross-part journeys",
        "pdd --product",
        "Do not change contracts/ in this run.",
    ] {
        assert!(journey.contains(words), "{words}: {journey}");
    }
    assert!(!journey.contains("pdd sim"));
}

#[test]
fn completion_accepts_stage_markers_and_closing_prs_without_weakening_prompt_only_guards() {
    let (_t, cwd) = coffee();
    let f = Fake::new(&cwd);
    three_slice_issues(&f);
    for (i, n) in [(81u64, 11u64), (82, 12), (83, 13)] {
        f.w().events.insert(i, vec![xref(n)]);
    }
    f.w().prs = vec![
        pr(
            11,
            "MERGED",
            "<!-- pdd-product: run=server-1 stage=prompt-pr -->\nCloses #81",
        ),
        pr(12, "MERGED", "Implement phone slice.\n\nCloses #82"),
        pr(
            13,
            "MERGED",
            "<!-- pdd-product: run=barista-1 stage=code -->",
        ),
    ];
    let n = next(&f);
    assert!(names(&n["ready"]).is_empty());
    assert_eq!(
        n["waiting"],
        json!([{ "run": "journeys", "needs": ["server-1"] }])
    );
    assert_eq!(names(&next_through(&f, "prompt-pr")["ready"]), ["journeys"]);
    f.w().prs[0] = pr(11, "MERGED", "Implement server slice.\nFixes #81");
    assert_eq!(names(&next(&f)["ready"]), ["journeys"]);
}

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

#[test]
fn rules_to_check_parse_from_tables_and_bullets_and_bad_tables_are_refused() {
    let map = format!("{LEDGER_MAP}{LEDGER_RULES}");
    let rules = parse_product_documents(&map, LEDGER_PLAN)
        .unwrap()
        .product
        .rules_to_check;
    let got: Vec<(&str, &str, &str)> = rules
        .iter()
        .map(|r| (r.id.as_str(), r.owner.as_str(), r.verified_by.as_str()))
        .collect();
    assert_eq!(
        got,
        [
            ("R01", "ledger", "native unit tests"),
            ("R02", "cli", "cli e2e tests"),
            ("R03", "trust", "audit tests"),
            ("R04", "all", "lint + tests"),
            ("R05", "*", "native unit tests"),
            ("R06", "ledger, trust", "compliance tests"),
            ("R07", "billing", "")
        ]
    );
    assert_eq!(rules[1].rule, "Support `--json` output on every command.");
    let bullets = format!("{LEDGER_MAP}## Rules to check\n- Reject blank input with a finite reason.\n- Keep timeouts below 5 seconds.\n");
    let rules = parse_product_documents(&bullets, LEDGER_PLAN)
        .unwrap()
        .product
        .rules_to_check;
    assert_eq!(
        rules
            .iter()
            .map(|r| (r.id.as_str(), r.owner.as_str(), r.rule.as_str()))
            .collect::<Vec<_>>(),
        [
            ("", "all", "Reject blank input with a finite reason."),
            ("", "all", "Keep timeouts below 5 seconds.")
        ]
    );
    assert!(parse_product_documents(LEDGER_MAP, LEDGER_PLAN)
        .unwrap()
        .product
        .rules_to_check
        .is_empty());
    let ci = format!("{LEDGER_MAP}## Rules to Check\n| ID | OWNER | rule | Verified by |\n|---|---|---|---|\n| R1 | ledger | Escape a \\| pipe cleanly. | unit test |\n");
    let rules = parse_product_documents(&ci, LEDGER_PLAN)
        .unwrap()
        .product
        .rules_to_check;
    assert_eq!(
        (
            rules[0].id.as_str(),
            rules[0].rule.as_str(),
            rules[0].verified_by.as_str()
        ),
        ("R1", "Escape a | pipe cleanly.", "unit test")
    );
    for bad in [
        "## Rules to check\n| Id | Owner | Rule |\n|---|---|---|\n| R1 | ledger | Missing col |\n",
        "## Rules to check\n| Id | Owner | Rule | Verified By |\n|---|---|---|---|\n| R1 | ledger | First | t |\n| R1 | cli | Dup | t |\n",
        "## Rules to check\n| Id | Owner | Rule | Verified By |\n|---|---|---|---|\n| R1 | - | Missing owner | t |\n",
        "## Rules to check\n| Id | Owner | Rule | Verified By |\n|---|---|---|---|\n| R1 | ledger |  | t |\n",
    ] {
        let err = parse_product_documents(&format!("{LEDGER_MAP}{bad}"), LEDGER_PLAN).unwrap_err();
        assert!(err.contains("product/map.md"), "{bad}: {err}");
    }
}

#[test]
fn start_puts_owned_shared_surface_and_wildcard_rules_in_the_issue_body() {
    let map = format!("{LEDGER_MAP}{LEDGER_RULES}");
    let (_t, cwd) = repo_with(&[("product/map.md", &map), ("product/plan.md", LEDGER_PLAN)]);
    let f = ledger_fake(&cwd);
    assert_eq!(start(&f, "ledger-1", true).exit_code, 0);
    assert_eq!(start(&f, "trust-1", true).exit_code, 0);
    let w = f.w.borrow();
    let (ledger, trust) = (&w.creates[0].2, &w.creates[1].2);
    assert!(ledger.contains("## Rules to check"));
    for line in [
        "- R01 (ledger): Reject negative share counts with a finite error. (Verified by: native unit tests)",
        "- R02 (cli): Support `--json` output on every command. (Verified by: cli e2e tests)",
        "- R04 (all):", "- R05 (*):", "- R06 (ledger, trust):",
        "Shared surfaces to update: cli (prompts/cli) [prompts/cli/command.prompt.md].",
        "contracts/trust.md", "contracts/ledger.md", "contracts/world.md",
    ] {
        assert!(ledger.contains(line), "{line}: {ledger}");
    }
    assert!(!ledger.contains("R03") && !ledger.contains("R07"));
    for line in [
        "- R03 (trust):",
        "- R04 (all):",
        "- R05 (*):",
        "- R06 (ledger, trust):",
    ] {
        assert!(trust.contains(line), "{line}");
    }
    assert!(
        !trust.contains("R01")
            && !trust.contains("R02")
            && !trust.contains("R07")
            && !trust.contains("Shared surfaces to update:")
    );
    drop(w);
    let legacy = format!("{LEDGER_MAP}## Rules to check\n- Always validate input bounds.\n");
    let (_t2, cwd2) = repo_with(&[
        ("product/map.md", &legacy),
        ("product/plan.md", LEDGER_PLAN),
    ]);
    let f2 = ledger_fake(&cwd2);
    assert_eq!(start(&f2, "cli-1", true).exit_code, 0);
    assert!(f2.w.borrow().creates[0]
        .2
        .contains("## Rules to check\n- Always validate input bounds."));
}

#[test]
fn shared_surface_syntaxes_reach_status_and_next() {
    let plan = "# Equity Ledger: plan\n\n## Boundaries\n| From | To | What crosses | Contract |\n|---|---|---|---|\n| cli | ledger | order_req | contracts/ledger.md |\n\n## Runs\n| Run | Part | Slice | Stories | Needs | Updates |\n|---|---|---|---|---|---|\n| trust-1 | trust | 1 | T01, T02 | plan PR | - |\n| ledger-1 | ledger, cli | 1 | L01, L02, C01 | trust-1 | cli |\n| cli-1 | cli | 1 | C01 | plan PR | - |\nShared surfaces (trust-1): cli\n";
    let parsed = parse_product_documents(LEDGER_MAP, plan).unwrap().product;
    let shared = |run: &str| {
        parsed
            .runs
            .iter()
            .find(|r| r.run == run)
            .unwrap()
            .shared_surfaces
            .clone()
    };
    assert_eq!(
        (shared("ledger-1"), shared("trust-1"), shared("cli-1")),
        (vec!["cli".to_string()], vec!["cli".to_string()], vec![])
    );
    for (from, bad) in [
        (
            "Shared surfaces (trust-1): cli",
            "Shared surfaces (trust-1): ghost",
        ),
        (
            "Shared surfaces (trust-1): cli",
            "Shared surfaces (nope-1): cli",
        ),
    ] {
        let err = parse_product_documents(LEDGER_MAP, &plan.replace(from, bad)).unwrap_err();
        assert!(err.contains("product/plan.md"), "{bad}: {err}");
    }
    let (_t, cwd) = repo_with(&[("product/map.md", LEDGER_MAP), ("product/plan.md", plan)]);
    let f = ledger_fake(&cwd);
    let s = status(&f);
    assert_eq!(run_row(&s, "ledger-1")["sharedSurfaces"], json!(["cli"]));
    assert!(run_row(&s, "cli-1").get("sharedSurfaces").is_none());
    let n = next(&f);
    let waiting = n["waiting"]
        .as_array()
        .unwrap()
        .iter()
        .find(|w| w["run"] == "ledger-1")
        .unwrap()
        .clone();
    assert_eq!(
        waiting,
        json!({ "run": "ledger-1", "needs": ["trust-1"], "sharedSurfaces": ["cli"] })
    );
    let human = text(&f, "status").message;
    assert!(
        human.contains("ledger-1: planned · shared surfaces: cli")
            && human.contains("trust-1: planned · shared surfaces: cli"),
        "{human}"
    );
    let human = text(&f, "next").message;
    assert!(
        human.contains("trust-1: shared surfaces: cli.")
            && human.contains("ledger-1: waits for trust-1 (shared surfaces: cli)."),
        "{human}"
    );
}

const LEDGER_PROMPTS: &[(&str, &str)] = &[
    ("prompts/ledger/cap-table.prompt.md", "# Cap table\n\nCalls `trust/audit.record` and `trust/approval.consume`.\n\n## Dependencies\nNone.\n"),
    ("prompts/trust/audit.prompt.md", "# Audit\n\nDefines `audit.record`.\n\n## Dependencies\nNone.\n"),
    ("prompts/trust/approval.prompt.md", "# Approval\n\nDefines `approval.consume`.\n\n## Dependencies\nNone.\n"),
    ("prompts/cli/command.prompt.md", "# CLI command\n\nCalls `ledger/cap-table.issue`.\n\n## Dependencies\nNone.\n"),
    ("examples/demo/prompts/unrelated.prompt.md", "# Demo\n\nExample.\n"),
];

#[test]
fn status_reports_prompt_inventory_drift_and_unwired_boundary_operations() {
    let mut files: Vec<(&str, &str)> = vec![
        ("product/map.md", LEDGER_MAP),
        ("product/plan.md", LEDGER_PLAN),
    ];
    files.extend_from_slice(LEDGER_PROMPTS);
    let (_t, cwd) = repo_with(&files);
    let f = ledger_fake(&cwd);
    assert_eq!(
        warnings(&status(&f)),
        "",
        "a matching inventory has no drift"
    );

    fs::remove_file(cwd.join("prompts/trust/approval.prompt.md")).unwrap();
    fs::write(
        cwd.join("prompts/ledger/extra.prompt.md"),
        "# Extra\n\nUnplanned prompt.\n",
    )
    .unwrap();
    let w = warnings(&status(&f));
    assert!(
        w.contains("Prompt inventory drift") && w.contains("prompts/trust/approval.prompt.md"),
        "{w}"
    );
    assert!(w.contains("prompts/ledger/extra.prompt.md"), "{w}");

    // Defining prompts naming their own ops, comments and near names do not wire a boundary.
    fs::write(
        cwd.join("prompts/trust/approval.prompt.md"),
        "# Approval\n\nImplements `trust/approval.consume`.\n",
    )
    .unwrap();
    fs::remove_file(cwd.join("prompts/ledger/extra.prompt.md")).unwrap();
    fs::write(cwd.join("prompts/ledger/cap-table.prompt.md"), "# Cap table\n\nCalls `trust/audit.record` after issuing shares.\n<!-- trust/approval.consume commented out -->\nMentions `other/approval.consume` and `approval.consume_v2` and `my_approval.consume`.\n").unwrap();
    fs::write(
        cwd.join("prompts/cli/command.prompt.md"),
        "# CLI command\n\nCalls `cap-table.{issue, list}`.\n",
    )
    .unwrap();
    let w = warnings(&status(&f));
    assert!(
        w.contains("Unwired boundary operation") && w.contains("trust/approval.consume"),
        "{w}"
    );
    for wired in [
        "trust/audit.record",
        "ledger/cap-table.issue",
        "cli/direct.bypass",
    ] {
        assert!(!w.contains(wired), "{wired}: {w}");
    }
}

#[test]
fn symlinked_product_documents_are_refused_and_symlinked_prompts_are_ignored() {
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let mut files: Vec<(&str, &str)> = vec![
            ("../outside/map.md", LEDGER_MAP),
            ("../outside/plan.md", LEDGER_PLAN),
            (
                "../outside/evil.prompt.md",
                "# Evil\n\nCalls `trust/approval.consume`.\n",
            ),
        ];
        files.extend(
            LEDGER_PROMPTS
                .iter()
                .filter(|(p, _)| !p.contains("cap-table"))
                .copied(),
        );
        files.push((
            "prompts/ledger/cap-table.prompt.md",
            "# Cap table\n\nCalls `trust/audit.record`.\n",
        ));
        let (_t, cwd) = repo_with(&files);
        let outside = cwd.join("../outside");
        fs::create_dir_all(cwd.join("product")).unwrap();
        let f = ledger_fake(&cwd);
        symlink(outside.join("map.md"), cwd.join("product/map.md")).unwrap();
        fs::write(cwd.join("product/plan.md"), LEDGER_PLAN).unwrap();
        assert!(read_product(&cwd, &f).unwrap_err().contains("symlink"));
        assert_eq!(start(&f, "ledger-1", true).exit_code, 1);
        fs::remove_file(cwd.join("product/map.md")).unwrap();
        fs::write(cwd.join("product/map.md"), LEDGER_MAP).unwrap();
        fs::remove_file(cwd.join("product/plan.md")).unwrap();
        symlink(outside.join("plan.md"), cwd.join("product/plan.md")).unwrap();
        assert!(
            read_product(&cwd, &f).unwrap_err().contains("symlink"),
            "never treated as a missing plan"
        );
        fs::remove_file(cwd.join("product/plan.md")).unwrap();
        fs::write(cwd.join("product/plan.md"), LEDGER_PLAN).unwrap();
        symlink(
            outside.join("evil.prompt.md"),
            cwd.join("prompts/ledger/symlink-consumer.prompt.md"),
        )
        .unwrap();
        let w = warnings(&status(&f));
        assert!(
            w.contains("trust/approval.consume"),
            "a symlinked consumer prompt wires nothing: {w}"
        );
        assert!(!w.contains("symlink-consumer"), "{w}");
        assert!(f.w.borrow().creates.is_empty());
        // A symlinked product/ folder is refused too.
        let (_t2, cwd2) = repo_with(&[
            ("outside/map.md", LEDGER_MAP),
            ("outside/plan.md", LEDGER_PLAN),
        ]);
        symlink(cwd2.join("outside"), cwd2.join("product")).unwrap();
        assert!(read_product(&cwd2, &ledger_fake(&cwd2))
            .unwrap_err()
            .contains("symlink"));
    }
}

// ---------- product-composition.test.mjs ----------

#[test]
fn product_documents_keep_boundaries_and_refuse_a_plan_without_runs() {
    let map =
        fs::read_to_string(repo_root().join("examples/coffee-pickup/product/map.md")).unwrap();
    let plan =
        fs::read_to_string(repo_root().join("examples/coffee-pickup/product/plan.md")).unwrap();
    let parsed = parse_product_documents(&map, &plan).unwrap();
    let contracts: Vec<&str> = parsed
        .boundaries
        .iter()
        .map(|b| b.contract.as_str())
        .collect();
    assert_eq!(
        contracts,
        ["contracts/phone-server.md", "contracts/server-barista.md"]
    );
    assert_eq!(
        parsed
            .product
            .stories
            .iter()
            .filter(|s| s.tag == "CORE")
            .count(),
        12
    );
    assert_eq!(parsed.product.runs.len(), 4);
    assert!(parse_product_documents(&map, "")
        .unwrap_err()
        .contains("no planned runs"));
}

#[test]
fn world_writer_tables_keep_escaped_cells_and_refuse_conflicting_writers() {
    let world = "# World\n| Key | Writer | Readers |\n|---|---|---|\n| `orders` | phone | server |\n| orders | phone | server |\n| display\\|state | phone | server |\n";
    let rows: Vec<(String, String)> = parse_product_world_writers(world)
        .unwrap()
        .into_iter()
        .map(|w| (w.key, w.writer))
        .collect();
    let want = [
        ("orders", "phone"),
        ("orders", "phone"),
        ("display|state", "phone"),
    ];
    assert_eq!(rows, want.map(|(k, w)| (k.to_string(), w.to_string())));
    assert!(
        parse_product_world_writers(&format!("{world}| orders | barista | phone |\n"))
            .unwrap_err()
            .contains("orders")
    );
    assert!(parse_product_world_writers("").unwrap().is_empty());
    assert!(parse_product_world_writers("| Key |\n|---|\n| orders |")
        .unwrap()
        .is_empty());
    assert!(parse_product_world_writers("| Key | Writer |\n|---|---|\n| orders | |").is_err());
}

// ---------- product.vectors.test.mjs ----------

/// Replays `test/runtime/product-*.json` scenarios whose resources map to
/// Rust ports. `runs.evidence` rows feed the saved-evidence port.
#[test]
fn product_prompt_space_vectors_replay_at_the_public_operations() {
    let names_ = [
        "map",
        "status",
        "next",
        "start",
        "issue-binding",
        "search-cache",
        "unavailable-actor",
        "repair-link",
        "unresolved-link",
        "worktree-links",
        "state-updates",
        "saved-checks",
    ];
    for name in names_ {
        let raw = fs::read_to_string(repo_root().join(format!("test/runtime/product-{name}.json")))
            .unwrap();
        let doc: Value = serde_json::from_str(&raw).unwrap();
        let sim = &doc["simulation"];
        let tpl = |res: &str| sim[res]["result_template"].clone();
        let tpl_json = |res: &str| -> Value {
            serde_json::from_str(tpl(res)["json"].as_str().unwrap_or("null")).unwrap()
        };
        let world = &doc["initial_world"];
        let files: HashMap<String, String> = world["files"]
            .as_object()
            .unwrap()
            .iter()
            .map(|(k, v)| (k.to_string(), v["content"].as_str().unwrap().to_string()))
            .collect();
        let f = Fake::new(Path::new("/"));
        {
            let mut w = f.w();
            w.files = Some(files);
            let repo = tpl("github.repository");
            w.repo = repo["repository"].as_str().unwrap().into();
            w.default_branch = repo["defaultBranch"].as_str().unwrap().into();
            w.plan_on_base = sim
                .get("repository.planOnBase")
                .is_none_or(|_| tpl("repository.planOnBase")["present"] == true);
            w.clock = tpl("clock.now")["milliseconds"].as_i64().unwrap_or(0);
            w.runs = tpl_json("runs.list")
                .as_array()
                .unwrap()
                .iter()
                .cloned()
                .map(local)
                .collect();
            let mut saved: Vec<SavedStoryEvidenceRow> = Vec::new();
            for source in ["savedChecks.evidence", "runs.evidence"] {
                if sim.get(source).is_none() {
                    continue;
                }
                let v = tpl_json(source);
                let rows = v.get("stories").cloned().unwrap_or(v);
                saved.extend(
                    rows.as_array()
                        .unwrap()
                        .iter()
                        .map(|r| SavedStoryEvidenceRow {
                            story: r["story"].as_str().unwrap().into(),
                            pass: r["pass"] == true,
                            current: r["current"] == true,
                            remote: false,
                            result: r["result"].as_str().unwrap_or("").into(),
                            at: r["at"].as_i64().unwrap_or(0),
                        }),
                );
            }
            w.saved = saved;
            let page = tpl_json("github.issuePage");
            w.issues = page["items"].as_array().cloned().unwrap_or_default();
            if sim.get("github.issueByNumber").is_some() {
                let found = tpl_json("github.issueByNumber");
                w.issue_hook = Some(Box::new(move |n, _| {
                    Some(Ok(if let Some(status) = found["status"].as_u64() {
                        IssueLookupByNumber::HttpError {
                            status: status as u16,
                            message: "Unavailable".into(),
                        }
                    } else if found["number"] == n {
                        IssueLookupByNumber::Found(record(&found))
                    } else {
                        IssueLookupByNumber::HttpError {
                            status: 404,
                            message: "Not Found".into(),
                        }
                    }))
                }));
            }
            w.actor = Ok(tpl_json("github.currentActor")
                .get("login")
                .and_then(Value::as_str)
                .map(str::to_string));
            if let Some(url) = tpl("github.createIssue")["url"].as_str() {
                w.create_reply = Some(Ok(url.to_string()));
            }
            // Saved state is shared across checkouts of one repository.
            w.state = world["state"]
                .as_object()
                .and_then(|s| s.values().next())
                .and_then(Value::as_str)
                .map(str::to_string);
            w.with_start = true;
        }
        for step in doc["steps"].as_array().unwrap() {
            let input = &step["input"];
            let cwd = PathBuf::from(input["cwd"].as_str().unwrap());
            {
                let mut w = f.w();
                w.gh = 0;
                w.searches.clear();
                w.direct.clear();
                w.actors = 0;
                w.writes = 0;
                w.locks = 0;
            }
            let fc = Fake {
                cwd: cwd.clone(),
                w: RefCell::new(std::mem::take(&mut *f.w())),
                native: None,
            };
            let op = step["operation"].as_str().unwrap();
            let result: Value = match op {
                "readProduct" => serde_json::to_value(read_product(&cwd, &fc).unwrap()).unwrap(),
                "productStatus" => {
                    serde_json::to_value(product_status(&cwd, None, None, &fc).unwrap()).unwrap()
                }
                "productNext" => {
                    serde_json::to_value(product_next(&cwd, None, None, &fc).unwrap()).unwrap()
                }
                "productStart" => {
                    let r = product_start(
                        &ProductCommandInput {
                            no_run: input["noRun"] == true,
                            agent: input["agent"].as_str().unwrap_or("codex"),
                            ..inp(&cwd, "start", input["run"].as_str())
                        },
                        &fc,
                    );
                    json!({ "issue": r.issue, "created": r.created, "started": r.started, "exitCode": r.exit_code, "message": r.message })
                }
                other => panic!("unmapped operation {other}"),
            };
            *f.w() = std::mem::take(&mut *fc.w());
            let w = f.w.borrow();
            for check in step["checks"].as_array().unwrap() {
                let path = check["path"].as_str().unwrap();
                let label = format!("{name}/{}/{path}", step["step_id"]);
                let actual = match check["target"].as_str().unwrap() {
                    "result" => result.pointer(path).cloned().unwrap_or(Value::Null),
                    "calls" => json!(match path.rsplit('/').next().unwrap() {
                        "product-github-issuePage" => w.searches.len(),
                        "product-github-issueByNumber" => w.direct.len(),
                        "product-github-currentActor" => w.actors,
                        "product-productState-write" => w.writes,
                        "product-productState-lock" | "product-productState-unlock" => w.locks,
                        other => panic!("unmapped call counter {other}"),
                    }),
                    "world" => match path {
                        "/creates" => json!(w.creates.len()),
                        "/starts" if check["op"] == "equals" => {
                            json!(w.starts.iter().map(|s| s.0).collect::<Vec<_>>())
                        }
                        "/starts" => json!(w.starts.len()),
                        p if p.starts_with("/creates/0/") => {
                            let (repo, title, body) = &w.creates[0];
                            json!(match p {
                                "/creates/0/repository" => repo,
                                "/creates/0/title" => title,
                                _ => body,
                            })
                        }
                        p if p.starts_with("/starts/") => {
                            let idx: usize = p.split('/').nth(2).unwrap().parse().unwrap();
                            match p.rsplit('/').next().unwrap() {
                                "issue" => json!(w.starts[idx].0),
                                _ => json!("feature"),
                            }
                        }
                        other => panic!("unmapped world path {other}"),
                    },
                    other => panic!("unmapped target {other}"),
                };
                let value = &check["value"];
                match check["op"].as_str().unwrap() {
                    "equals" if path == "/starts" && check["target"] == "world" => {
                        let want: Vec<Value> = value
                            .as_array()
                            .unwrap()
                            .iter()
                            .map(|s| s["issue"].clone())
                            .collect();
                        assert_eq!(actual, json!(want), "{label}");
                    }
                    "equals" => assert_eq!(&actual, value, "{label}"),
                    "not_equals" => assert_ne!(&actual, value, "{label}"),
                    "count" => assert_eq!(
                        actual
                            .as_array()
                            .map_or_else(|| actual.as_u64().unwrap_or(0) as usize, Vec::len),
                        value.as_u64().unwrap() as usize,
                        "{label}"
                    ),
                    "contains" => assert!(
                        actual.as_str().unwrap().contains(value.as_str().unwrap()),
                        "{label}"
                    ),
                    other => panic!("unmapped op {other}"),
                }
            }
        }
    }
}
