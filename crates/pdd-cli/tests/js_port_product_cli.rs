//! Rust ports of JS product tests that run the real `pdd` binary (fake `gh`
//! on PATH, temporary HOME and state, never real GitHub), plus the saved-check
//! reader rules from the unsent and follow-up vectors (`pdd product status`
//! reads saved checks through `pdd_runtime::client::saved_evidence`).

use pdd_runtime::{capture_source_summary, read_saved_story_evidence, SavedStoryEvidenceInput};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::OnceLock;
use tempfile::TempDir;

fn shared_runtime_client_home() -> PathBuf {
    static DIR: OnceLock<TempDir> = OnceLock::new();
    DIR.get_or_init(|| tempfile::tempdir().unwrap())
        .path()
        .to_path_buf()
}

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

struct Repo {
    _tmp: TempDir,
    root: PathBuf,
    cwd: PathBuf,
    bin: PathBuf,
    log: PathBuf,
    data: PathBuf,
}

/// The coffee example committed on `branch` with a GitHub origin and an empty fake-gh folder.
fn coffee_repo(branch: &str) -> Repo {
    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let cwd = root.join("repo");
    copy_dir(&repo_root().join("test/fixtures/coffee-pickup"), &cwd);
    git(&cwd, &["init", "-q", "-b", branch]);
    git(
        &cwd,
        &[
            "remote",
            "add",
            "origin",
            "https://github.com/example/coffee.git",
        ],
    );
    git(&cwd, &["add", "-A"]);
    git(&cwd, &["commit", "-qm", "reviewed plan"]);
    let (bin, data) = (root.join("fake-bin"), root.join("gh-data"));
    fs::create_dir_all(&bin).unwrap();
    fs::create_dir_all(&data).unwrap();
    for dir in ["home", "state"] {
        fs::create_dir_all(root.join(dir)).unwrap();
    }
    Repo {
        log: root.join("gh-calls.log"),
        _tmp: tmp,
        root,
        cwd,
        bin,
        data,
    }
}

impl Repo {
    /// Writes the fake `gh`: it logs each call on one line, then runs `body`.
    fn gh(&self, body: &str) {
        let script = format!(
            "#!/bin/sh\nprintf '%s' \"$*\" | tr '\\n' ' ' >> '{log}'\nprintf '\\n' >> '{log}'\nDATA='{data}'\n{body}\nprintf 'Unexpected gh call: %s\\n' \"$*\" >&2\nexit 2\n",
            log = self.log.display(),
            data = self.data.display(),
        );
        let path = self.bin.join("gh");
        fs::write(&path, script).unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
    }
    fn command(&self, cwd: &Path, args: &[&str]) -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
        let path = std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string());
        cmd.args(args)
            .current_dir(cwd)
            .env("HOME", self.root.join("home"))
            .env("PDD_STATE_DIR", self.root.join("state"))
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env("PATH", format!("{}:{path}", self.bin.display()));
        cmd
    }
    fn pdd(&self, cwd: &Path, args: &[&str]) -> Output {
        self.command(cwd, args).output().unwrap()
    }
    fn calls(&self) -> Vec<String> {
        fs::read_to_string(&self.log)
            .unwrap_or_default()
            .lines()
            .map(str::to_string)
            .collect()
    }
    fn state_files(&self) -> Vec<Value> {
        let dir = self.cwd.join(".git/pdd/products");
        let mut out = Vec::new();
        for entry in fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_some_and(|e| e == "json") {
                out.push(serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap());
            }
        }
        out
    }
    fn state_path(&self) -> PathBuf {
        let name = sha256_hex(b"example/coffee");
        self.cwd
            .join(".git/pdd/products")
            .join(format!("{name}.json"))
    }
}

fn sha256_hex(bytes: &[u8]) -> String {
    pdd_infra::glob_regex::sha256_hex(bytes)
}

fn text(out: &Output) -> String {
    format!(
        "stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn repo_json(branch: &str) -> String {
    format!("repo) printf '%s' '{{\"nameWithOwner\":\"example/coffee\",\"defaultBranchRef\":{{\"name\":\"{branch}\"}},\"url\":\"https://github.com/example/coffee\"}}'; exit 0;;")
}

fn issue_json(run: &str, n: u64, author: &str, association: &str) -> String {
    json!({ "number": n, "body": format!("<!-- pdd-product: run={run} -->"), "user": { "login": author },
        "author_association": association, "created_at": "2026-10-01T00:00:00Z", "state": "OPEN" })
    .to_string()
}

fn percent_decode(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            if let Ok(b) = u8::from_str_radix(&text[i + 1..i + 3], 16) {
                out.push(b);
                i += 3;
                continue;
            }
        }
        out.push(if bytes[i] == b'+' { b' ' } else { bytes[i] });
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

// ---------- product.test.mjs / product-review.test.mjs ----------

#[test]
fn product_next_resolves_a_nested_folder_with_a_fake_gh_and_no_runtime() {
    let r = coffee_repo("alpha");
    r.gh(&format!("case \"$1\" in\n{}\nesac\nprintf '%s' '{{\"items\":[],\"total_count\":0,\"incomplete_results\":false}}'; exit 0", repo_json("alpha")));
    let nested = r.cwd.join("nested");
    fs::create_dir_all(&nested).unwrap();
    let out = r.pdd(&nested, &["product", "next"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("server-1, phone-1, barista-1")
            && stdout.contains("pdd product start phone-1"),
        "{stdout}"
    );
}

#[test]
fn bare_pdd_product_prints_the_product_help() {
    let r = coffee_repo("alpha");
    let bare = r.pdd(&r.cwd, &["product"]);
    let help = r.pdd(&r.cwd, &["product", "--help"]);
    assert_eq!((bare.status.code(), help.status.code()), (Some(0), Some(0)));
    assert!(bare.stderr.is_empty(), "{}", text(&bare));
    assert_eq!(bare.stdout, help.stdout);
    assert!(String::from_utf8_lossy(&bare.stdout).contains("pdd product status"));
}

#[test]
fn status_next_and_start_search_once_with_bounded_pages() {
    let r = coffee_repo("alpha");
    let issue = issue_json("phone-1", 81, "member", "MEMBER");
    r.gh(&format!(
        "case \"$1\" in\n{}\napi) case \"$2\" in\n search/issues*) printf '%s' '{{\"items\":[{issue}],\"total_count\":1,\"incomplete_results\":false}}'; exit 0;;\n */issues/81) printf '%s' '{issue}'; exit 0;;\n */timeline*) printf '[]'; exit 0;;\n user) printf '%s' '{{\"login\":\"member\"}}'; exit 0;;\n esac;;\nesac",
        repo_json("alpha")
    ));
    for args in [
        &["product", "status"][..],
        &["product", "next"],
        &["product", "start", "phone-1", "--no-run"],
    ] {
        let out = r.pdd(&r.cwd, args);
        assert_eq!(out.status.code(), Some(0), "{args:?}: {}", text(&out));
    }
    let calls = r.calls();
    let searches: Vec<&String> = calls
        .iter()
        .filter(|c| c.starts_with("api search/issues?"))
        .collect();
    assert_eq!(searches.len(), 1, "{calls:?}");
    assert!(calls
        .iter()
        .all(|c| !c.contains("--slurp") && !c.contains("--paginate")));
    let endpoint = percent_decode(searches[0].split(' ').nth(1).unwrap());
    assert!(
        endpoint.contains("per_page=10")
            && endpoint.contains("in:body")
            && endpoint.contains("<!-- pdd-product: run="),
        "{endpoint}"
    );
}

// ---------- product-followup.test.mjs ----------

#[test]
fn separate_processes_persist_a_paged_snapshot_and_a_prepared_issue() {
    let r = coffee_repo("release");
    let page = |range: std::ops::Range<u64>| {
        let items: Vec<String> = range
            .map(|n| issue_json("journeys", n, "outsider", "NONE"))
            .collect();
        format!(
            "{{\"items\":[{}],\"total_count\":11,\"incomplete_results\":false}}",
            items.join(",")
        )
    };
    let created = issue_json("phone-1", 201, "maintainer", "MEMBER");
    r.gh(&format!(
        "case \"$1\" in\n{repo}\nissue) [ \"$2\" = create ] && touch \"$DATA/201\" && printf '%s' 'https://github.com/example/coffee/issues/201' && exit 0;;\napi) case \"$2\" in\n user) printf 'HTTP 403: account unavailable' >&2; exit 1;;\n search/issues*'&page=1&'*) printf '%s' '{p1}'; exit 0;;\n search/issues*'&page=2&'*) printf '%s' '{p2}'; exit 0;;\n */issues/201) [ -f \"$DATA/201\" ] && printf '%s' '{created}' && exit 0;;\n */timeline*) printf '[]'; exit 0;;\n esac;;\nesac",
        repo = repo_json("release"), p1 = page(80..90), p2 = page(90..91)
    ));
    for args in [&["product", "status"][..], &["product", "next"]] {
        let out = r.pdd(&r.cwd, args);
        assert_eq!(out.status.code(), Some(0), "{args:?}: {}", text(&out));
    }
    for _ in 0..2 {
        let out = r.pdd(&r.cwd, &["product", "start", "phone-1", "--no-run"]);
        assert_eq!(out.status.code(), Some(0), "{}", text(&out));
        assert!(
            String::from_utf8_lossy(&out.stdout).contains("Issue #201"),
            "{}",
            text(&out)
        );
    }
    let calls = r.calls();
    let searches: Vec<&String> = calls
        .iter()
        .filter(|c| c.starts_with("api search/issues?"))
        .collect();
    // status: one two-page search; next: none (fresh cache); first start: one refresh before creating; second start: none.
    assert_eq!(searches.len(), 4, "{calls:?}");
    assert_eq!(calls.iter().filter(|c| c.starts_with("issue ")).count(), 1);
    assert_eq!(
        calls.iter().filter(|c| c.starts_with("api user")).count(),
        3,
        "one account lookup per searching command"
    );
    assert!(calls.iter().any(|c| c.contains("/issues/201")));
    for call in &searches {
        let endpoint = percent_decode(call.split(' ').nth(1).unwrap());
        assert!(
            endpoint.contains("per_page=10")
                && endpoint.contains("in:body")
                && endpoint.contains("<!-- pdd-product: run="),
            "{endpoint}"
        );
        assert!(
            call.contains("--jq") && call.contains("author_association"),
            "{call}"
        );
        assert!(!call.contains("--paginate") && !call.contains("--slurp"));
    }
    let states = r.state_files();
    assert_eq!(states.len(), 1);
    let state = &states[0];
    assert_eq!(
        (state["repository"].as_str(), state["version"].as_u64()),
        (Some("example/coffee"), Some(2))
    );
    assert!(
        state.get("productRoot").is_none(),
        "the state is shared by every checkout"
    );
    assert_eq!(
        state["bindings"],
        json!([{ "run": "phone-1", "issue": 201 }])
    );
    assert_eq!(state["search"]["items"].as_array().unwrap().len(), 11);
}

// ---------- product-last-fixes.test.mjs ----------

#[test]
fn two_parallel_starts_keep_both_links_without_holding_the_state_lock_while_creating() {
    let r = coffee_repo("release");
    r.gh(&format!(
        "case \"$1\" in\n{repo}\nissue) body=''\n  while [ $# -gt 0 ]; do [ \"$1\" = --body ] && body=$2; shift; done\n  case \"$body\" in *run=phone-1*) n=201; run=phone-1;; *) n=202; run=server-1;; esac\n  touch \"$DATA/$n.ready\"; i=0\n  while [ ! -f \"$DATA/201.ready\" ] || [ ! -f \"$DATA/202.ready\" ]; do i=$((i+1)); if [ $i -gt 300 ]; then echo 'creation barrier timed out' >&2; exit 2; fi; sleep 0.02; done\n  printf '{{\"number\":%s,\"body\":\"<!-- pdd-product: run=%s -->\",\"user\":{{\"login\":\"member\"}},\"author_association\":\"MEMBER\",\"created_at\":\"2026-10-01T00:00:00Z\"}}' \"$n\" \"$run\" > \"$DATA/$n.json\"\n  printf 'https://github.com/example/coffee/issues/%s' \"$n\"; exit 0;;\napi) case \"$2\" in\n search/issues*) printf '%s' '{{\"items\":[],\"total_count\":0,\"incomplete_results\":false}}'; exit 0;;\n */timeline*) printf '[]'; exit 0;;\n user) printf '%s' '{{\"login\":\"member\"}}'; exit 0;;\n */issues/*) cat \"$DATA/${{2##*/}}.json\"; exit 0;;\n esac;;\nesac",
        repo = repo_json("release")
    ));
    let children: Vec<_> = ["phone-1", "server-1"]
        .iter()
        .map(|run| {
            r.command(&r.cwd, &["product", "start", run, "--no-run"])
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped())
                .spawn()
                .unwrap()
        })
        .collect();
    for child in children {
        let out = child.wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(0), "{}", text(&out));
    }
    let bindings: Vec<Value> = r
        .state_files()
        .iter()
        .flat_map(|s| s["bindings"].as_array().cloned().unwrap_or_default())
        .collect();
    assert!(
        bindings.contains(&json!({ "run": "phone-1", "issue": 201 })),
        "{bindings:?}"
    );
    assert!(
        bindings.contains(&json!({ "run": "server-1", "issue": 202 })),
        "{bindings:?}"
    );
}

#[test]
fn the_native_issue_lookup_keeps_the_actual_http_status() {
    for status in [404, 503] {
        let r = coffee_repo("alpha");
        fs::create_dir_all(r.state_path().parent().unwrap()).unwrap();
        fs::write(r.state_path(), json!({ "version": 2, "repository": "example/coffee", "bindings": [{ "run": "phone-1", "issue": 80 }] }).to_string()).unwrap();
        r.gh(&format!(
            "case \"$1\" in\n{}\napi) case \"$2\" in\n search/issues*) printf '%s' '{{\"items\":[],\"total_count\":0,\"incomplete_results\":false}}'; exit 0;;\n */timeline*) printf '[]'; exit 0;;\n user) printf '%s' '{{\"login\":\"member\"}}'; exit 0;;\n */issues/80) printf 'HTTP/2.0 {status} Failure\\r\\ncontent-type: application/json\\r\\n\\r\\n{{\"message\":\"lookup failed\"}}'; exit 1;;\n esac;;\nesac",
            repo_json("alpha")
        ));
        let out = r.pdd(&r.cwd, &["product", "status", "--json"]);
        assert_eq!(out.status.code(), Some(0), "{}", text(&out));
        let s: Value = serde_json::from_slice(&out.stdout).unwrap();
        let phone = s["runs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|x| x["run"] == "phone-1")
            .unwrap()
            .clone();
        assert_eq!(phone["state"], "unverified", "{status}");
        assert!(r
            .calls()
            .iter()
            .any(|c| c.contains("issues/80") && c.contains("--include")));
        let state: Value =
            serde_json::from_str(&fs::read_to_string(r.state_path()).unwrap()).unwrap();
        let kept = state["bindings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|b| b["run"] == "phone-1");
        assert_eq!(
            kept,
            status != 404,
            "only a confirmed 404 removes the saved link"
        );
    }
}

#[test]
fn a_live_state_lock_keeps_its_owner_and_start_fails_busy() {
    let r = coffee_repo("alpha");
    r.gh(&format!("case \"$1\" in\n{}\napi) case \"$2\" in\n search/issues*) printf '%s' '{{\"items\":[],\"total_count\":0,\"incomplete_results\":false}}'; exit 0;;\n */timeline*) printf '[]'; exit 0;;\n esac;;\nesac", repo_json("alpha")));
    let lock = PathBuf::from(format!("{}.lock", r.state_path().display()));
    fs::create_dir_all(lock.parent().unwrap()).unwrap();
    let owner = json!({ "pid": std::process::id(), "token": "another-command" }).to_string();
    fs::write(&lock, &owner).unwrap();
    let out = r.pdd(&r.cwd, &["product", "start", "phone-1", "--no-run"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("busy"),
        "{}",
        text(&out)
    );
    assert_eq!(fs::read_to_string(&lock).unwrap(), owner);
    assert!(
        !r.calls().iter().any(|c| c.starts_with("issue ")),
        "no issue is created"
    );
}

// ---------- product-unsent-checks / product-saved-checks-followup: product status ----------

fn uuid(n: u64) -> String {
    format!("11111111-1111-4111-8111-{n:012}")
}

fn capture_sha(repo: &Path, tests: &[String]) -> String {
    let mut env: BTreeMap<String, String> = std::env::vars().collect();
    env.insert(
        "PDD_RUNTIME_CLIENT_HOME".to_string(),
        shared_runtime_client_home().to_string_lossy().into_owned(),
    );
    capture_source_summary(repo, Some(tests), &env)
        .unwrap()
        .sha256
}

fn passing_receipt(id: &str, steps: &Value, criteria: &[&str]) -> Value {
    let checks: Vec<Value> = steps[0]["checks"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| {
            let mut c = c.clone();
            c["expected"] = c["value"].clone();
            c["actual"] = c["value"].clone();
            c["passed"] = json!(true);
            c
        })
        .collect();
    json!({ "requestId": id, "id": id, "command": "check", "state": "passed", "usage": { "calls": 1 },
        "result": { "exitCode": 0, "refusals": [], "report": {
            "criterion_results": criteria.iter().map(|c| json!({ "criterion_id": c, "status": "passed" })).collect::<Vec<_>>(),
            "samples": [{ "sample": 1, "steps": [{ "step_id": steps[0]["step_id"], "result": { "ok": true }, "checks": checks }] }] } } })
}

fn write_batch(state: &Path, batch: &Value, receipts: &[(String, Value)]) {
    let dir = state.join("batches").join(batch["batch"].as_str().unwrap());
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("batch.json"), batch.to_string()).unwrap();
    for (id, receipt) in receipts {
        fs::write(dir.join(format!("{id}.json")), receipt.to_string()).unwrap();
    }
}

fn snapshot(dir: &Path) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in fs::read_dir(&d).unwrap() {
            let p = e.unwrap().path();
            let key = p.strip_prefix(dir).unwrap().to_string_lossy().into_owned();
            if p.is_dir() {
                stack.push(p.clone());
                out.insert(key, "dir".to_string());
            } else {
                out.insert(key, sha256_hex(&fs::read(&p).unwrap()));
            }
        }
    }
    out
}

/// Four genuine current server passes, then a later batch on the same files
/// that sent none of its checks (request_ids []): progress keeps 4 of 4, the
/// read changes no saved file, and a later file edit is seen by the next status.
#[test]
fn unsent_checks_never_count_and_status_sees_the_next_file_edit() {
    for intent in [Some("check"), None] {
        let r = coffee_repo("alpha");
        let raw =
            fs::read_to_string(repo_root().join("test/runtime/product-saved-checks.json")).unwrap();
        let doc: Value = serde_json::from_str(&raw).unwrap();
        for (k, v) in doc["initial_world"]["files"].as_object().unwrap() {
            let target = r.cwd.join(k.strip_prefix("/project/").unwrap());
            fs::create_dir_all(target.parent().unwrap()).unwrap();
            fs::write(&target, v["content"].as_str().unwrap()).unwrap();
        }
        fs::write(r.cwd.join("prompts/order.prompt.md"), "# Order\n\n<details><summary>Runtime interface</summary>\n\n```json\n{\"status\":\"approved\",\"entries\":[{\"operation\":\"place\",\"input_schema\":{\"type\":\"object\"},\"result_schema\":{\"type\":\"object\"}}],\"calls\":[],\"resources\":[],\"conventions\":[]}\n```\n</details>\n").unwrap();
        let steps = json!([{ "step_id": "step-1", "entry_path": "prompts/order.prompt.md", "operation": "place",
            "checks": [{ "criterion_id": "AC1", "target": "result", "path": "/ok", "op": "equals", "value": true }] }]);
        let ids = ["S01", "S02", "S03", "S04"];
        let tests: Vec<String> = ids
            .iter()
            .map(|id| format!("tests/{id}-saved.json"))
            .collect();
        for id in ids {
            let story = format!("user_stories/{id}-saved.md");
            fs::create_dir_all(r.cwd.join("user_stories")).unwrap();
            fs::create_dir_all(r.cwd.join("tests")).unwrap();
            fs::write(
                r.cwd.join(&story),
                format!("# {id}\n\n## Acceptance criteria\n\n1. Order succeeds.\n"),
            )
            .unwrap();
            fs::write(r.cwd.join(format!("tests/{id}-saved.json")), json!({ "schema_version": "prompt-runtime.program-scenario.v1",
                "story_path": story, "criteria": [{ "id": "AC1", "text": "Order succeeds." }], "initial_world": {}, "simulation": {},
                "context": [], "steps": steps.clone() }).to_string()).unwrap();
        }
        git(&r.cwd, &["add", "-A"]);
        git(&r.cwd, &["commit", "-qm", "stories"]);
        git(&r.cwd, &["update-ref", "refs/remotes/origin/alpha", "HEAD"]);
        let run_dir = r.cwd.join(".git/pdd/runs/81");
        fs::create_dir_all(&run_dir).unwrap();
        fs::write(run_dir.join("status.json"), json!({ "v": 1, "number": 81, "workflow": "feature", "root": r.cwd.to_string_lossy(),
            "productMarker": "<!-- pdd-product: run=server-1 -->", "state": "running", "done": {}, "runtimeHistory": [],
            "stage": { "id": "prompt-story" } }).to_string()).unwrap();
        let sha = capture_sha(&r.cwd, &tests);
        let state = r.root.join("state");
        let row = |id: &str, request_ids: Vec<String>, state_label: &str| {
            json!({ "story": format!("{id}-saved"),
            "story_path": format!("user_stories/{id}-saved.md"), "test": format!("tests/{id}-saved.json"), "request_ids": request_ids,
            "state": state_label, "max_calls": 18, "criteria_total": 1, "criterion_texts": { "AC1": "Order succeeds." }, "steps": steps.clone() })
        };
        let mut receipts = Vec::new();
        let mut rows = Vec::new();
        for (i, id) in ids.iter().enumerate() {
            let rid = uuid(i as u64 + 1);
            receipts.push((rid.clone(), passing_receipt(&rid, &steps, &["AC1"])));
            let mut sent = row(id, vec![rid], "passed");
            sent["ended_at"] = json!(2000);
            rows.push(sent);
        }
        let mut first = json!({ "version": 1, "batch": "20261030-120000-0001", "root": r.cwd.to_string_lossy(), "intent": "check",
            "created_at": "2026-10-30T12:00:00.000Z", "source_sha256": sha, "rows": rows });
        let lint = uuid(99);
        let mut later = json!({ "version": 1, "batch": "20261030-130000-0002", "root": r.cwd.to_string_lossy(), "intent": "check",
            "created_at": "2026-10-30T13:00:00.000Z", "source_sha256": sha,
            "rows": ids.iter().map(|id| row(id, vec![], "not_run")).collect::<Vec<_>>(),
            "lint": { "request_ids": [lint], "state": "passed" } });
        if intent.is_none() {
            first.as_object_mut().unwrap().remove("intent");
            later.as_object_mut().unwrap().remove("intent");
        }
        write_batch(&state, &first, &receipts);
        write_batch(
            &state,
            &later,
            &[(
                lint.clone(),
                json!({ "requestId": lint, "id": lint, "command": "lint", "state": "passed", "ended_at": 6000 }),
            )],
        );
        let issue = issue_json("server-1", 81, "member", "MEMBER");
        r.gh(&format!(
            "case \"$1\" in\n{}\napi) case \"$2\" in\n search/issues*) printf '%s' '{{\"items\":[{issue}],\"total_count\":1,\"incomplete_results\":false}}'; exit 0;;\n */timeline*) printf '[]'; exit 0;;\n */issues/81) printf '%s' '{issue}'; exit 0;;\n esac;;\nesac",
            repo_json("alpha")
        ));
        let before = snapshot(&state.join("batches"));
        let status = |r: &Repo| -> Value {
            let out = r
                .command(&r.cwd, &["product", "status", "--json"])
                .env("PDD_RUNTIME_URL", "invalid-reader-must-not-resolve-runtime")
                .output()
                .unwrap();
            assert_eq!(out.status.code(), Some(0), "{}", text(&out));
            serde_json::from_slice(&out.stdout).unwrap()
        };
        let s = status(&r);
        assert_eq!(
            s["parts"][1],
            json!({ "part": "server", "total": 4, "pass": 4, "stale": 0, "notRun": 0 }),
            "{intent:?}"
        );
        assert_eq!(
            s["slices"][0],
            json!({ "slice": "1", "total": 13, "pass": 4, "stale": 0, "notRun": 9 })
        );
        assert_eq!(s["runs"][0]["state"], "running (step: prompt-story)");
        let next = r.pdd(&r.cwd, &["product", "next"]);
        assert!(
            String::from_utf8_lossy(&next.stdout)
                .contains("journeys: waits for server-1, phone-1, barista-1"),
            "{}",
            text(&next)
        );
        assert_eq!(
            snapshot(&state.join("batches")),
            before,
            "reading progress changes no saved check"
        );
        // The next status after a file edit no longer treats these passes as current.
        fs::write(
            r.cwd.join("tests/S01-saved.json"),
            fs::read_to_string(r.cwd.join("tests/S01-saved.json"))
                .unwrap()
                .replace("Order succeeds.", "Order succeeds now."),
        )
        .unwrap();
        let s = status(&r);
        assert_eq!(s["parts"][1]["pass"], 0, "{intent:?}: {}", s["parts"][1]);
        assert_eq!(s["parts"][1]["stale"], 4);
    }
}

// ---------- product-unsent-checks vectors and formal matrix (saved-check reader) ----------

const STEP_PROMPT: &str = "# Server\n\n<details><summary>Runtime interface</summary>\n\n```json\n{\"status\":\"approved\",\"entries\":[{\"operation\":\"check_order\",\"input_schema\":{\"type\":\"object\"},\"result_schema\":{\"type\":\"object\"}},{\"operation\":\"observe\",\"input_schema\":{\"type\":\"object\"},\"result_schema\":{\"type\":\"object\"}}],\"calls\":[],\"resources\":[],\"conventions\":[]}\n```\n</details>\n";

/// A small repository whose selected tests the reader can capture for real.
fn reader_repo() -> (TempDir, PathBuf) {
    let tmp = tempfile::tempdir().unwrap();
    let repo = fs::canonicalize(tmp.path()).unwrap().join("repo");
    let scenario = |story: &str, entry: &str, op: &str| {
        json!({ "schema_version": "prompt-runtime.program-scenario.v1", "story_path": story,
        "criteria": [{ "id": "AC1", "text": "Synthetic complete criterion." }], "initial_world": {}, "simulation": {}, "context": [],
        "steps": [{ "step_id": "s", "entry_path": entry, "operation": op, "input": {},
            "checks": [{ "criterion_id": "AC1", "target": "result", "path": "/ok", "op": "equals", "value": true }] }] }).to_string()
    };
    let files = [
        ("prompts/server.prompt.md", STEP_PROMPT.to_string()),
        ("prompts/example.prompt.md", STEP_PROMPT.to_string()),
        (
            "user_stories/server/S01-one.md",
            "# S01\n\n## Acceptance criteria\n\n1. Synthetic complete criterion.\n".to_string(),
        ),
        (
            "user_stories/server/S02-two.md",
            "# S02\n\n## Acceptance criteria\n\n1. Synthetic complete criterion.\n".to_string(),
        ),
        (
            "user_stories/one.md",
            "# One\n\n## Acceptance criteria\n\n1. Synthetic complete criterion.\n".to_string(),
        ),
        (
            "user_stories/two.md",
            "# Two\n\n## Acceptance criteria\n\n1. Synthetic complete criterion.\n".to_string(),
        ),
        (
            "tests/S01-one.json",
            scenario(
                "user_stories/server/S01-one.md",
                "prompts/server.prompt.md",
                "check_order",
            ),
        ),
        (
            "tests/S02-two.json",
            scenario(
                "user_stories/server/S02-two.md",
                "prompts/server.prompt.md",
                "check_order",
            ),
        ),
        (
            "tests/a.json",
            scenario(
                "user_stories/one.md",
                "prompts/example.prompt.md",
                "observe",
            ),
        ),
        (
            "tests/b.json",
            scenario(
                "user_stories/two.md",
                "prompts/example.prompt.md",
                "observe",
            ),
        ),
    ];
    for (rel, content) in files {
        let p = repo.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, content).unwrap();
    }
    git(&repo, &["init", "-q"]);
    git(&repo, &["add", "-A"]);
    git(&repo, &["commit", "-qm", "init"]);
    (tmp, repo)
}

fn read(repo: &Path, state: &Path, comparison: Option<&Path>) -> (Vec<Value>, Vec<String>) {
    let mut env = BTreeMap::new();
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state.to_string_lossy().into_owned(),
    );
    env.insert("HOME".to_string(), state.to_string_lossy().into_owned());
    env.insert(
        "PDD_RUNTIME_CLIENT_HOME".to_string(),
        shared_runtime_client_home().to_string_lossy().into_owned(),
    );
    let reply = read_saved_story_evidence(
        &SavedStoryEvidenceInput {
            root: repo,
            comparison_root: comparison,
            any_root: false,
            limit: None,
        },
        &env,
    );
    let mut rows: Vec<Value> = reply.stories.iter().map(|s| json!({ "story": s.story, "pass": s.pass, "current": s.current, "result": s.result, "at": s.at })).collect();
    rows.sort_by_key(|v| v.to_string());
    (rows, reply.warnings)
}

fn sorted(v: &Value) -> Vec<Value> {
    let mut rows = v.as_array().cloned().unwrap_or_default();
    rows.sort_by_key(|v| v.to_string());
    rows
}

fn hints(warnings: &[String]) -> usize {
    warnings
        .iter()
        .filter(|w| {
            let l = w.to_lowercase();
            l.contains("older checks") && l.contains("not counted") && l.contains("pdd test")
        })
        .count()
}

/// Builds one owner world from `test/fixtures/product-unsent-checks-cases.json` rules.
#[allow(clippy::too_many_arguments)]
fn unsent_world(
    vectors: &Value,
    case: &Value,
    repo: &Path,
    state: &Path,
    intent_absent: bool,
    unsent_state: Option<&str>,
    lint_state: Option<&str>,
    unsent_first: bool,
    shas: &mut HashMap<Vec<String>, String>,
) {
    let canonical = &vectors["canonical_full_record"];
    let base_receipt = vectors["receipts"]
        .as_object()
        .unwrap()
        .values()
        .next()
        .unwrap()
        .clone();
    let map_test = |t: &str| {
        t.replace("test/runtime/one.json", "tests/S01-one.json")
            .replace("test/runtime/two.json", "tests/S02-two.json")
            .replace("test/runtime/", "tests/")
    };
    let mut seq = 1u64;
    for (index, spec) in case["batches"].as_array().unwrap().iter().enumerate() {
        let mut batch = canonical.clone();
        batch["batch"] = json!(format!("20261030-120000-{index:04}"));
        batch["root"] = json!(repo.to_string_lossy());
        batch["created_at"] = spec["created_at"].clone();
        if intent_absent {
            batch.as_object_mut().unwrap().remove("intent");
        }
        let mut receipts: Vec<(String, Value)> = Vec::new();
        let mut rows = Vec::new();
        for input in spec["rows"].as_array().unwrap() {
            let mut row = canonical["rows"][0].clone();
            row["story"] = input["story"].clone();
            row["test"] = json!(map_test(input["test"].as_str().unwrap()));
            row.as_object_mut().unwrap().remove("ended_at");
            let attempt = input["attempt"].as_str().unwrap();
            if attempt == "unsent" {
                row["request_ids"] = json!([]);
                row["state"] = json!(unsent_state.or(input["state"].as_str()).unwrap());
                if let Some(at) = input.get("ended_at") {
                    row["ended_at"] = at.clone();
                }
                rows.push(row);
                continue;
            }
            let id = uuid(seq);
            seq += 1;
            let mut receipt = base_receipt.clone();
            receipt["requestId"] = json!(id);
            receipt["id"] = json!(id);
            receipt["state"] = json!(attempt);
            row["request_ids"] = json!([id]);
            row["state"] = json!(attempt);
            row["ended_at"] = input["sent_at"].clone();
            if attempt == "failed" {
                for c in receipt["result"]["report"]["criterion_results"]
                    .as_array_mut()
                    .unwrap()
                {
                    c["status"] = json!("failed");
                }
                for c in receipt["result"]["report"]["samples"][0]["steps"][0]["checks"]
                    .as_array_mut()
                    .unwrap()
                {
                    c["passed"] = json!(false);
                }
            }
            if input["prior_passing_attempt"] == true {
                let prior = uuid(seq);
                seq += 1;
                row["request_ids"] = json!([prior, id]);
                let mut p = base_receipt.clone();
                p["requestId"] = json!(prior);
                p["id"] = json!(prior);
                receipts.push((prior, p));
            }
            let defect = input["receipt_defect"].as_str().unwrap_or("");
            match defect {
                "wrong-requestId" => {
                    receipt["requestId"] = json!(uuid(seq));
                    seq += 1;
                }
                "wrong-id" => {
                    receipt["id"] = json!(uuid(seq));
                    seq += 1;
                }
                "wrong-command" => receipt["command"] = json!("try"),
                "refused-receipt" => receipt["state"] = json!("refused"),
                "incomplete-criteria" => {
                    receipt["result"]["report"]["criterion_results"] = json!([])
                }
                "failed-selected-check" => {
                    receipt["result"]["report"]["samples"][0]["steps"][0]["checks"][0]["passed"] =
                        json!(false)
                }
                "" | "missing-receipt" => {}
                other => panic!("unmapped receipt defect {other}"),
            }
            if defect != "missing-receipt" {
                receipts.push((id, receipt));
            }
            rows.push(row);
        }
        if unsent_first {
            rows.reverse();
        }
        let tests: Vec<String> = rows
            .iter()
            .map(|r| r["test"].as_str().unwrap().to_string())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let sha = shas
            .entry(tests.clone())
            .or_insert_with(|| capture_sha(repo, &tests))
            .clone();
        batch["source_sha256"] = json!(spec["source_sha256"].as_str().map_or(sha, str::to_string));
        batch["rows"] = json!(rows);
        let lint = uuid(seq);
        seq += 1;
        let lint_state = lint_state
            .or(spec["lint"]["state"].as_str())
            .unwrap_or("passed");
        batch["lint"] = json!({ "request_ids": [lint], "state": lint_state });
        receipts.push((lint.clone(), json!({ "requestId": lint, "id": lint, "command": "lint", "state": lint_state, "ended_at": spec["lint"]["ended_at"] })));
        if case.get("unreferenced_receipt").is_some() {
            let (id, receipt) = vectors["receipts"]
                .as_object()
                .unwrap()
                .iter()
                .next()
                .unwrap();
            receipts.push((id.clone(), receipt.clone()));
            batch["lint"]["request_ids"] = json!([id]);
        }
        write_batch(state, &batch, &receipts);
    }
}

#[test]
fn unsent_check_vectors_replay_on_the_saved_check_reader() {
    let raw =
        fs::read_to_string(repo_root().join("test/fixtures/product-unsent-checks-cases.json"))
            .unwrap();
    let vectors: Value = serde_json::from_str(&raw).unwrap();
    let (_t, repo) = reader_repo();
    let mut shas = HashMap::new();
    let mut worlds = 0;
    for case in vectors["cases"].as_array().unwrap() {
        let list = |key: &str| -> Vec<Option<String>> {
            case.get(key)
                .and_then(Value::as_array)
                .map_or(vec![None], |a| {
                    a.iter().map(|v| v.as_str().map(str::to_string)).collect()
                })
        };
        for intent in case["intent_variants"].as_array().unwrap() {
            for unsent_state in list("unsent_state_variants") {
                for lint_state in list("lint_state_variants") {
                    for order in list("row_order_variants") {
                        let state = tempfile::tempdir().unwrap();
                        unsent_world(
                            &vectors,
                            case,
                            &repo,
                            state.path(),
                            intent == "absent",
                            unsent_state.as_deref(),
                            lint_state.as_deref(),
                            order.as_deref() == Some("unsent-first"),
                            &mut shas,
                        );
                        let (rows, _) = read(&repo, state.path(), Some(&repo));
                        assert_eq!(
                            rows,
                            sorted(&case["expected"]["summaries"]),
                            "{} {intent} {unsent_state:?} {lint_state:?} {order:?}",
                            case["case"]
                        );
                        worlds += 1;
                    }
                }
            }
        }
    }
    assert!(worlds >= 40, "{worlds}");
}

fn formal_row(test: &str, story: &str) -> Value {
    json!({ "story": story, "test": test, "request_ids": [], "state": "not_run", "max_calls": 18, "criteria_total": 1,
        "criterion_texts": { "AC1": "Synthetic complete criterion." },
        "steps": [{ "step_id": "observe", "entry_path": "prompts/example.prompt.md", "operation": "observe",
            "checks": [{ "criterion_id": "AC1", "target": "result", "path": "/ok", "op": "equals", "value": true }] }] })
}

struct Sent<'a> {
    test: &'a str,
    status: &'a str,
    at: i64,
    prior_attempt: bool,
    defect: Option<fn(&mut Value)>,
}

fn sent<'a>(test: &'a str, status: &'a str, at: i64) -> Sent<'a> {
    Sent {
        test,
        status,
        at,
        prior_attempt: false,
        defect: None,
    }
}

/// Writes batches of the formal unsent world (story `user_stories/one.md`, tests a and b).
fn formal_world(
    repo: &Path,
    state: &Path,
    specs: &[Vec<Sent<'_>>],
    intent_absent: bool,
    current: bool,
) {
    let tests = vec!["tests/a.json".to_string(), "tests/b.json".to_string()];
    let sha = if current {
        capture_sha(repo, &tests)
    } else {
        "b".repeat(64)
    };
    let mut seq = 0u64;
    for (index, spec) in specs.iter().enumerate() {
        let mut receipts = Vec::new();
        let mut rows = Vec::new();
        for input in spec {
            let mut row = formal_row(input.test, "user_stories/one.md");
            if input.status == "unsent" {
                row["state"] = json!("passed");
                row["ended_at"] = json!(input.at);
            } else {
                seq += 1;
                let id = uuid(seq);
                row["request_ids"] = json!([id]);
                row["ended_at"] = json!(input.at);
                row["state"] = json!(input.status);
                let mut receipt = passing_receipt(&id, &row["steps"], &["AC1"]);
                let receipt_state = if input.status == "missingreceipt" {
                    "passed"
                } else {
                    input.status
                };
                receipt["state"] = json!(receipt_state);
                if receipt_state == "failed" {
                    receipt["result"]["report"]["criterion_results"][0]["status"] = json!("failed");
                    receipt["result"]["report"]["samples"][0]["steps"][0]["checks"][0]["passed"] =
                        json!(false);
                }
                if input.prior_attempt {
                    seq += 1;
                    let prior = uuid(seq);
                    row["request_ids"] = json!([prior, id]);
                    receipts.push((
                        prior.clone(),
                        passing_receipt(&prior, &row["steps"], &["AC1"]),
                    ));
                }
                if let Some(defect) = input.defect {
                    defect(&mut receipt);
                }
                if input.status != "missingreceipt" {
                    receipts.push((id, receipt));
                }
            }
            rows.push(row);
        }
        seq += 1;
        let lint = uuid(seq);
        receipts.push((lint.clone(), json!({ "requestId": lint, "id": lint, "command": "lint", "state": "passed", "ended_at": 999_999 })));
        let mut batch = json!({ "version": 1, "batch": format!("20261030-120000-{index:04}"), "root": repo.to_string_lossy(), "intent": "check",
            "source_sha256": sha, "created_at": chrono_iso(1000 + index as i64 * 2000), "rows": rows, "lint": { "request_ids": [lint], "state": "passed" } });
        if intent_absent {
            batch.as_object_mut().unwrap().remove("intent");
        }
        write_batch(state, &batch, &receipts);
    }
}

fn chrono_iso(ms: i64) -> String {
    format!("1970-01-01T00:00:{:02}.{:03}Z", ms / 1000, ms % 1000)
}

fn summary(pass: bool, current: bool, at: i64) -> Value {
    json!({ "story": "user_stories/one.md", "pass": pass, "current": current, "result": if pass { "✓" } else { "no verdict" }, "at": at })
}

/// product-unsent-checks.formal.test.mjs: 5^2 statuses x 2 intents x 2 prior-pass states x 2 source states.
#[test]
fn unsent_formal_matrix_two_test_coverage_negative_evidence_and_source_identity() {
    let (_t, repo) = reader_repo();
    let statuses = ["unsent", "passed", "failed", "unknown", "missingreceipt"];
    let mut worlds = 0;
    for first in statuses {
        for second in statuses {
            for intent_absent in [false, true] {
                for prior in [true, false] {
                    for current in [true, false] {
                        let mut specs = Vec::new();
                        if prior {
                            specs.push(vec![
                                sent("tests/a.json", "passed", 2000),
                                sent("tests/b.json", "passed", 2200),
                            ]);
                        }
                        let states = [first, second];
                        specs.push(vec![
                            sent(
                                "tests/a.json",
                                first,
                                if first == "unsent" { 999_999 } else { 4000 },
                            ),
                            sent(
                                "tests/b.json",
                                second,
                                if second == "unsent" { 999_999 } else { 4500 },
                            ),
                        ]);
                        let mut expected = Vec::new();
                        if prior {
                            expected.push(summary(true, current, 2200));
                        }
                        let sent_at: Vec<(&str, i64)> = states
                            .iter()
                            .enumerate()
                            .filter(|(_, s)| **s != "unsent")
                            .map(|(i, s)| (*s, 4000 + i as i64 * 500))
                            .collect();
                        if !sent_at.is_empty() {
                            let negative = sent_at.iter().any(|(s, _)| *s != "passed");
                            if negative || sent_at.len() == 2 {
                                expected.push(summary(
                                    !negative,
                                    current,
                                    sent_at.iter().map(|(_, at)| *at).max().unwrap(),
                                ));
                            }
                        }
                        let state = tempfile::tempdir().unwrap();
                        formal_world(&repo, state.path(), &specs, intent_absent, current);
                        let (rows, warnings) = read(&repo, state.path(), Some(&repo));
                        let label = format!("{first}/{second}/absent={intent_absent}/prior={prior}/current={current}");
                        assert_eq!(rows, sorted(&json!(expected)), "{label}");
                        assert_eq!(
                            warnings.iter().collect::<BTreeSet<_>>().len(),
                            warnings.len(),
                            "{label}: unique warnings"
                        );
                        worlds += 1;
                    }
                }
            }
        }
    }
    assert_eq!(worlds, 200);
}

#[test]
fn a_latest_sent_attempt_needs_its_own_matching_receipt_despite_an_earlier_pass() {
    let (_t, repo) = reader_repo();
    let defects: [fn(&mut Value); 5] = [
        |r| r["requestId"] = json!(uuid(800)),
        |r| r["id"] = json!(uuid(801)),
        |r| r["command"] = json!("try"),
        |r| r["state"] = json!("refused"),
        |r| r["result"]["report"]["samples"][0]["steps"][0]["checks"][0]["passed"] = json!(false),
    ];
    for intent_absent in [false, true] {
        for (i, defect) in defects.iter().map(Some).chain([None]).enumerate() {
            let state = tempfile::tempdir().unwrap();
            let latest = Sent {
                test: "tests/a.json",
                status: if defect.is_some() {
                    "passed"
                } else {
                    "unknown"
                },
                at: 4000,
                prior_attempt: true,
                defect: defect.copied(),
            };
            let specs = vec![
                vec![
                    sent("tests/a.json", "passed", 2000),
                    sent("tests/b.json", "passed", 2200),
                ],
                vec![latest, sent("tests/b.json", "unsent", 999_999)],
            ];
            formal_world(&repo, state.path(), &specs, intent_absent, true);
            let (rows, _) = read(&repo, state.path(), Some(&repo));
            assert_eq!(
                rows,
                sorted(&json!([
                    summary(true, true, 2200),
                    summary(false, true, 4000)
                ])),
                "defect {i} absent={intent_absent}"
            );
        }
    }
}

// ---------- product-saved-checks-followup (formal + vectors): row rules ----------

#[test]
fn saved_check_row_rules_for_legacy_and_explicit_check_batches() {
    let (_t, repo) = reader_repo();
    let tests = vec!["tests/S01-one.json".to_string()];
    let sha = capture_sha(&repo, &tests);
    let steps = json!([{ "step_id": "s", "entry_path": "prompts/server.prompt.md", "operation": "check_order",
        "checks": [{ "criterion_id": "AC1", "target": "result", "path": "/ok", "op": "equals", "value": true }] }]);
    type Edit = fn(&mut Value);
    struct Case {
        name: &'static str,
        intent: Option<&'static str>,
        row: Edit,
        receipt: Edit,
        second_row: Option<Edit>,
        sha: Option<&'static str>,
        no_compare: bool,
        stories: usize,
        pass: usize,
        current: usize,
        hints: usize,
    }
    let keep: Edit = |_| {};
    let case = |name, intent, row, receipt, stories, pass, current, hints| Case {
        name,
        intent,
        row,
        receipt,
        second_row: None,
        sha: None,
        no_compare: false,
        stories,
        pass,
        current,
        hints,
    };
    let mut cases = vec![
        case("legacy complete row", None, keep, keep, 1, 1, 1, 0),
        case(
            "legacy without text metadata",
            None,
            |r| {
                r.as_object_mut().unwrap().remove("criterion_texts");
            },
            keep,
            1,
            1,
            1,
            0,
        ),
        case(
            "legacy missing ceiling",
            None,
            |r| {
                r.as_object_mut().unwrap().remove("max_calls");
            },
            keep,
            0,
            0,
            0,
            1,
        ),
        case(
            "legacy zero ceiling",
            None,
            |r| r["max_calls"] = json!(0),
            keep,
            0,
            0,
            0,
            1,
        ),
        case(
            "legacy ceiling above 1000",
            None,
            |r| r["max_calls"] = json!(1001),
            keep,
            0,
            0,
            0,
            1,
        ),
        case(
            "legacy fraction ceiling",
            None,
            |r| r["max_calls"] = json!(1.5),
            keep,
            0,
            0,
            0,
            1,
        ),
        case(
            "legacy zero criteria",
            None,
            |r| r["criteria_total"] = json!(0),
            keep,
            0,
            0,
            0,
            1,
        ),
        case(
            "legacy empty steps",
            None,
            |r| r["steps"] = json!([]),
            keep,
            0,
            0,
            0,
            1,
        ),
        case(
            "legacy blank operation",
            None,
            |r| r["steps"][0]["operation"] = json!(" "),
            keep,
            0,
            0,
            0,
            1,
        ),
        case(
            "legacy duplicate step",
            None,
            |r| {
                let s = r["steps"][0].clone();
                r["steps"].as_array_mut().unwrap().push(s);
            },
            keep,
            0,
            0,
            0,
            1,
        ),
        case(
            "legacy empty checks",
            None,
            |r| r["steps"][0]["checks"] = json!([]),
            keep,
            0,
            0,
            0,
            1,
        ),
        case(
            "legacy incomplete criterion coverage",
            None,
            |r| {
                r.as_object_mut().unwrap().remove("criterion_texts");
            },
            |a| a["result"]["report"]["criterion_results"] = json!([]),
            1,
            0,
            1,
            1,
        ),
        case(
            "legacy full failed receipt",
            None,
            |r| {
                r.as_object_mut().unwrap().remove("criterion_texts");
            },
            |a| {
                a["state"] = json!("failed");
                a["result"]["report"]["criterion_results"][0]["status"] = json!("failed");
                a["result"]["report"]["samples"][0]["steps"][0]["checks"][0]["passed"] =
                    json!(false);
            },
            1,
            0,
            1,
            0,
        ),
        case(
            "explicit check keeps current row rules without a ceiling",
            Some("check"),
            |r| {
                r.as_object_mut().unwrap().remove("max_calls");
            },
            keep,
            1,
            1,
            1,
            0,
        ),
        case(
            "lint-only intent",
            Some("lint-only"),
            keep,
            keep,
            0,
            0,
            0,
            0,
        ),
        case("try intent", Some("try"), keep, keep, 0, 0, 0, 0),
    ];
    cases.push(Case {
        second_row: Some(|r| {
            r.as_object_mut().unwrap().remove("max_calls");
        }),
        ..case(
            "legacy one invalid row rejects the batch",
            None,
            keep,
            keep,
            0,
            0,
            0,
            1,
        )
    });
    cases.push(Case {
        sha: Some("bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"),
        ..case("legacy source changed", None, keep, keep, 1, 1, 0, 0)
    });
    cases.push(Case {
        no_compare: true,
        ..case(
            "legacy without a comparison folder",
            None,
            keep,
            keep,
            1,
            1,
            0,
            0,
        )
    });
    for c in &cases {
        let state = tempfile::tempdir().unwrap();
        let mut rows = Vec::new();
        let mut receipts = Vec::new();
        for (i, test) in ["tests/S01-one.json", "tests/S02-two.json"]
            .iter()
            .enumerate()
            .take(if c.second_row.is_some() { 2 } else { 1 })
        {
            let id = uuid(i as u64 + 1);
            let mut row = json!({ "story": format!("user_stories/server/S0{}-x.md", i + 1), "test": test, "request_ids": [id], "state": "passed", "ended_at": 2000,
                "max_calls": 18, "criteria_total": 1, "criterion_texts": { "AC1": "Synthetic complete criterion." }, "steps": steps.clone() });
            (c.row)(&mut row);
            if i == 1 {
                (c.second_row.unwrap())(&mut row);
            }
            let mut receipt = passing_receipt(&id, &steps, &["AC1"]);
            (c.receipt)(&mut receipt);
            rows.push(row);
            receipts.push((id, receipt));
        }
        let batch_tests: Vec<String> = rows
            .iter()
            .map(|r| r["test"].as_str().unwrap().to_string())
            .collect();
        let batch_sha = if batch_tests.len() == 1 {
            sha.clone()
        } else {
            capture_sha(&repo, &batch_tests)
        };
        let mut batch = json!({ "version": 1, "batch": "20261030-120000-0000", "root": repo.to_string_lossy(), "created_at": "1970-01-01T00:00:01.000Z",
            "source_sha256": c.sha.map_or(batch_sha, str::to_string), "rows": rows });
        if let Some(intent) = c.intent {
            batch["intent"] = json!(intent);
        }
        write_batch(state.path(), &batch, &receipts);
        let before = snapshot(state.path());
        let (rows, warnings) = read(
            &repo,
            state.path(),
            if c.no_compare { None } else { Some(&repo) },
        );
        let count = |k: &str| rows.iter().filter(|r| r[k] == true).count();
        assert_eq!(
            (
                rows.len(),
                count("pass"),
                count("current"),
                hints(&warnings)
            ),
            (c.stories, c.pass, c.current, c.hints),
            "{}: {warnings:?}",
            c.name
        );
        assert_eq!(
            snapshot(state.path()),
            before,
            "{}: reading changes no saved file",
            c.name
        );
    }
    // Several ineligible legacy batches still give one hint.
    let state = tempfile::tempdir().unwrap();
    let edits: [fn(&mut Value); 2] = [
        |r| {
            r.as_object_mut().unwrap().remove("max_calls");
        },
        |r| {
            r["steps"][0].as_object_mut().unwrap().remove("entry_path");
        },
    ];
    for (i, edit) in edits.iter().enumerate() {
        let id = uuid(i as u64 + 1);
        let mut row = json!({ "story": "user_stories/server/S01-x.md", "test": "tests/S01-one.json", "request_ids": [id], "state": "passed", "ended_at": 2000,
            "max_calls": 18, "criteria_total": 1, "steps": steps.clone() });
        edit(&mut row);
        write_batch(
            state.path(),
            &json!({ "version": 1, "batch": format!("20261030-120000-000{i}"), "root": repo.to_string_lossy(),
            "created_at": "1970-01-01T00:00:01.000Z", "source_sha256": sha, "rows": [row] }),
            &[(id.clone(), passing_receipt(&id, &steps, &["AC1"]))],
        );
    }
    let (rows, warnings) = read(&repo, state.path(), Some(&repo));
    assert_eq!((rows.len(), hints(&warnings)), (0, 1), "{warnings:?}");
    // A selected test that cannot be captured leaves the Story readable but never current.
    let state = tempfile::tempdir().unwrap();
    let id = uuid(1);
    let row = json!({ "story": "user_stories/server/S01-x.md", "test": "tests/S01-one.json", "request_ids": [id], "state": "passed", "ended_at": 2000,
        "max_calls": 18, "criteria_total": 1, "criterion_texts": { "AC1": "Synthetic complete criterion." }, "steps": steps.clone() });
    write_batch(
        state.path(),
        &json!({ "version": 1, "batch": "20261030-120000-0000", "root": repo.to_string_lossy(), "intent": "check",
        "created_at": "1970-01-01T00:00:01.000Z", "source_sha256": sha, "rows": [row] }),
        &[(id.clone(), passing_receipt(&id, &steps, &["AC1"]))],
    );
    let selected = repo.join("tests/S01-one.json");
    fs::set_permissions(&selected, fs::Permissions::from_mode(0o000)).unwrap();
    let (rows, warnings) = read(&repo, state.path(), Some(&repo));
    fs::set_permissions(&selected, fs::Permissions::from_mode(0o644)).unwrap();
    assert_eq!(
        (
            rows.len(),
            rows[0]["pass"].clone(),
            rows[0]["current"].clone()
        ),
        (1, json!(true), json!(false)),
        "{rows:?} {warnings:?}"
    );
    assert!(!warnings.is_empty());
}

// ---------- product-composition.test.mjs: journey selection ----------

#[test]
fn test_journeys_files_selects_root_journeys_by_exact_id_in_discovery_order() {
    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap().join("repo");
    copy_dir(&repo_root().join("test/fixtures/harbor"), &root);
    let source: Value =
        serde_json::from_str(&fs::read_to_string(root.join("tests/place-order.json")).unwrap())
            .unwrap();
    let story = fs::read_to_string(root.join(source["story_path"].as_str().unwrap())).unwrap();
    let add = |name: &str, story_path: &str| {
        let p = root.join(story_path);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, &story).unwrap();
        let mut doc = source.clone();
        doc["story_path"] = json!(story_path);
        fs::write(root.join(format!("tests/{name}.json")), doc.to_string()).unwrap();
    };
    add("J1", "user_stories/journeys/J1.md");
    add("J10", "user_stories/journeys/J10.md");
    add("nested", "examples/x/user_stories/journeys/nested.md");
    git(&root, &["init", "-q"]);
    git(&root, &["add", "-A"]);
    let home = tmp.path().join("home");
    fs::create_dir_all(&home).unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(args)
            .current_dir(&root)
            .env("HOME", &home)
            .env("PDD_STATE_DIR", tmp.path().join("state"))
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env("PDD_RUNTIME_URL", "http://127.0.0.1:9")
            .output()
            .unwrap()
    };
    let one = run(&["test", "--journeys", "J1", "--files"]);
    assert_eq!(one.status.code(), Some(0), "{}", text(&one));
    let out = String::from_utf8_lossy(&one.stdout);
    assert!(out.contains("tests/J1.json"), "{out}");
    for other in [
        "tests/J10.json",
        "tests/nested.json",
        "tests/place-order.json",
    ] {
        assert!(!out.contains(other), "{other}: {out}");
    }
    let all = run(&["test", "--journeys", "--files"]);
    let out = String::from_utf8_lossy(&all.stdout);
    assert!(
        out.contains("tests/J1.json")
            && out.contains("tests/J10.json")
            && !out.contains("tests/nested.json"),
        "{}",
        text(&all)
    );
    let unknown = run(&["test", "--journeys", "J99", "--files"]);
    assert_eq!(unknown.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&unknown.stderr).contains("Unknown journey J99"),
        "{}",
        text(&unknown)
    );
    add("J1-b", "user_stories/journeys/J1-b.md");
    git(&root, &["add", "-A"]);
    let ambiguous = run(&["test", "--journeys", "J1", "--files"]);
    assert_eq!(ambiguous.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&ambiguous.stderr).contains("Ambiguous journey J1"),
        "{}",
        text(&ambiguous)
    );
}
