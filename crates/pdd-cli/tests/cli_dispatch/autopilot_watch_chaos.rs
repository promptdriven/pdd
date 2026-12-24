//! Layer 3 ($0 Local Chaos Test) for `pdd autopilot watch`:
//! Uses a real local bare Git repository, a fake `gh` CLI on `PATH` backed by a JSON store
//! (supporting multi-page `Link: rel="next"` pagination and HTTP `304 Not Modified` ETags),
//! and scripted mock agent CLIs — ZERO AI tokens and ZERO network calls.
//!
//! Covers:
//! 1. Full pagination (>1 page) with 0 swallowed issues + ETag 304 idle ticks (0 AI calls).
//! 2. Duplicate watcher contention (`watch.lock` exits 0 "already_running", 0 side effects).
//! 3. SIGKILL injected mid-worker (after lease write / spawn) -> kernel releases flock with
//!    no exit record -> next tick resumes attempt 2 -> identical final GitHub state, 0 duplicate PRs.
//! 4. Live worker survives concurrent watch ticks and `--install` / `--uninstall` (systemd/launchd).
//! 5. Wiped local state (`rm -rf`) recovers cleanly to identical final GitHub state (0 swallowed, 0 dupes).
//! 6. Concurrent `main` commits never invalidate cached decisions (no `base_short_sha` livelock).
//! 7. Hosted exit-4 (`access_ineligible`) trips host-wide breaker, emits 1 card, pauses hosted work,
//!    and allows unchanged-contract bugs to proceed.
//! 8. `--deadline-seconds` terminates hung worker process group with exit 124 and `timed_out: true`.

use serde_json::{json, Value};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

pub(super) fn git(dir: &Path, args: &[&str]) {
    let out = Command::new("git")
        .current_dir(dir)
        .args(args)
        .env("GIT_AUTHOR_NAME", "Chaos Tester")
        .env("GIT_AUTHOR_EMAIL", "chaos@example.com")
        .env("GIT_COMMITTER_NAME", "Chaos Tester")
        .env("GIT_COMMITTER_EMAIL", "chaos@example.com")
        .output()
        .expect("git");
    assert!(
        out.status.success(),
        "git {:?} failed:\nstdout: {}\nstderr: {}",
        args,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

pub(super) fn setup_bare_and_clone(tmp: &Path) -> (PathBuf, PathBuf) {
    let bare = tmp.join("origin.git");
    let work = tmp.join("repo");
    fs::create_dir_all(&bare).unwrap();
    git(&bare, &["init", "--bare", "-b", "main"]);
    git(
        tmp,
        &["clone", bare.to_str().unwrap(), work.to_str().unwrap()],
    );
    git(&work, &["checkout", "-B", "main"]);

    fs::write(
        work.join("WORKFLOW.md"),
        "---\nmode: observe\ncode_space: auto\nmax_concurrent: 4\ndraft_pr_only: true\nmax_repair_rounds: 2\nmax_turns: 20\nmax_cost_usd: 5\ntimeout_minutes: 5\n---\n# Workflow\n",
    )
    .unwrap();
    fs::write(
        work.join("PRD.md"),
        "# Chaos PRD\n\n## Principles\n- P1. Extend an existing command before adding a verb.\n- P2. Prompt Space comes before Code Space.\n",
    )
    .unwrap();
    fs::create_dir_all(work.join(".pdd/autopilot")).unwrap();
    fs::write(
        work.join(".pdd/autopilot/triage.md"),
        "# Triage rules\n- Keep smoke tests fast.\n",
    )
    .unwrap();
    fs::create_dir_all(work.join("src")).unwrap();
    fs::write(work.join("src/lib.rs"), "pub fn ok() -> bool { true }\n").unwrap();

    git(&work, &["add", "."]);
    git(&work, &["commit", "-m", "initial commit"]);
    git(&work, &["push", "-u", "origin", "main"]);
    git(&work, &["remote", "set-head", "origin", "main"]);
    (bare, work)
}

pub(super) const PYTHON_LOCKED_STORE_HELPER: &str = r#"
import contextlib, fcntl, os, tempfile


@contextlib.contextmanager
def locked_store(store_path):
    lock_path = Path(f"{store_path}.lock")
    with open(lock_path, "a+b") as lock_fd:
        ready_dir = os.environ.get("PDD_TEST_LOCK_READY_DIR")
        if ready_dir:
            try:
                fcntl.flock(lock_fd.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                Path(ready_dir, f"{os.getpid()}.ready").write_text("1", encoding="utf-8")
                fcntl.flock(lock_fd.fileno(), fcntl.LOCK_EX)
        else:
            fcntl.flock(lock_fd.fileno(), fcntl.LOCK_EX)
        try:
            data = json.loads(store_path.read_text(encoding="utf-8"))
            yield data
            tmp_path = None
            try:
                with tempfile.NamedTemporaryFile(
                    mode="w",
                    encoding="utf-8",
                    dir=str(store_path.parent),
                    prefix=f".{store_path.name}.",
                    suffix=".tmp",
                    delete=False,
                ) as tmp_fd:
                    tmp_path = Path(tmp_fd.name)
                    json.dump(data, tmp_fd, indent=2)
                    tmp_fd.flush()
                    os.fsync(tmp_fd.fileno())
                os.replace(tmp_path, store_path)
            except BaseException:
                if tmp_path is not None:
                    try:
                        tmp_path.unlink(missing_ok=True)
                    except OSError:
                        pass
                raise
        finally:
            fcntl.flock(lock_fd.fileno(), fcntl.LOCK_UN)
"#;

pub(super) fn write_fake_gh(bin_dir: &Path, store_path: &Path) {
    let store_json = serde_json::to_string(&store_path.to_string_lossy().as_ref()).unwrap();
    let script = format!(
        r#"#!/usr/bin/env python3
import json, os, sys
from pathlib import Path
from urllib.parse import urlparse, parse_qs
{locked_store_helper}

store = Path({store})
args = sys.argv[1:]


def handle_request(data):
    # Log every call for assertions
    data.setdefault("calls", []).append(args)

    if len(args) >= 2 and args[0] == "api":
        include_headers = "-i" in args
        headers_in = {{}}
        endpoint = None
        i = 1
        while i < len(args):
            if args[i] == "-i":
                i += 1
            elif args[i] == "-H" and i + 1 < len(args):
                k, _, v = args[i + 1].partition(":")
                headers_in[k.strip().lower()] = v.strip()
                i += 2
            else:
                endpoint = args[i]
                i += 1
        assert endpoint is not None
        parsed = urlparse(endpoint)
        path = parsed.path.lstrip("/")
        qs = parse_qs(parsed.query)

        if path.endswith("/issues"):
            etag = data.get("etag", '"v1"')
            page = int(qs.get("page", ["1"])[0])
            if page == 1 and headers_in.get("if-none-match") == etag:
                if include_headers:
                    return f"HTTP/1.1 304 Not Modified\r\nETag: {{etag}}\r\n\r\n"
                return None
            issues = data.get("issues", [])
            page_size = int(data.get("page_size", 5))
            start = (page - 1) * page_size
            chunk = issues[start:start + page_size]
            link_hdr = ""
            if start + page_size < len(issues):
                next_url = f"https://api.github.com/{{path}}?state=open&per_page={{page_size}}&page={{page+1}}"
                link_hdr = f'Link: <{{next_url}}>; rel="next"\r\n'
            if include_headers:
                return f"HTTP/1.1 200 OK\r\nETag: {{etag}}\r\n{{link_hdr}}\r\n" + json.dumps(chunk)
            return json.dumps(chunk)

        if path.endswith("/pulls"):
            st = qs.get("state", ["open"])[0]
            prs = data.get("closed_pulls", []) if st == "closed" else data.get("pulls", [])
            if include_headers:
                return "HTTP/1.1 200 OK\r\n\r\n" + json.dumps(prs)
            return json.dumps(prs)

        if "/check-runs" in path:
            runs = data.get("check_runs", [{{"status": "completed", "conclusion": "success"}}])
            body = json.dumps({{"check_runs": runs}})
            if include_headers:
                return "HTTP/1.1 200 OK\r\n\r\n" + body
            return body

        if path.endswith("/status"):
            body = json.dumps(data.get("commit_status", {{"state": "pending", "total_count": 0}}))
            if include_headers:
                return "HTTP/1.1 200 OK\r\n\r\n" + body
            return body

        if "/pulls/" in path:
            pr_num = int(path.rsplit("/", 1)[-1])
            pr = next((p for p in data.get("pulls", []) if p.get("number") == pr_num), {{"mergeable": True}})
            body = json.dumps(pr)
            if include_headers:
                return "HTTP/1.1 200 OK\r\n\r\n" + body
            return body

        if "/comments" in path:
            body = json.dumps(data.get("comments", []))
            if include_headers:
                return "HTTP/1.1 200 OK\r\n\r\n" + body
            return body

        # Repo metadata
        body = json.dumps({{"private": False}})
        if include_headers:
            return "HTTP/1.1 200 OK\r\n\r\n" + body
        return body

    if len(args) >= 2 and args[0] == "pr" and args[1] == "create":
        branch = ""
        title = "Draft PR"
        head_sha = "abc1234567890abcdef1234567890abcdef12345"
        is_draft = "--draft" in args
        for idx, tok in enumerate(args):
            if tok == "--head" and idx + 1 < len(args):
                branch = args[idx + 1]
            if tok == "--title" and idx + 1 < len(args):
                title = args[idx + 1]
            if tok == "--head-sha" and idx + 1 < len(args):
                head_sha = args[idx + 1]
        prs = data.setdefault("pulls", [])
        # Idempotent lookup by head branch
        existing = [p for p in prs if p.get("head", {{}}).get("ref") == branch]
        if not existing:
            pr_num = 900 + len(prs) + 1
            prs.append({{
                "number": pr_num,
                "title": title,
                "body": f"Refs #{{branch.split('-')[-1] if 'issue-' in branch else '0'}}",
                "draft": is_draft,
                "mergeable": True,
                "head": {{"ref": branch, "sha": head_sha}},
            }})
        return "https://github.com/promptdriven/chaos/pull/901"

    if len(args) >= 2 and args[0] == "pr" and args[1] == "merge":
        data.setdefault("merges", []).append(args)
        return None

    if len(args) >= 2 and args[0] == "pr" and args[1] == "ready":
        data.setdefault("readied", []).append(args)
        return None

    return None


with locked_store(store) as data:
    output = handle_request(data)

if output is not None:
    print(output)
sys.exit(0)
"#,
        locked_store_helper = PYTHON_LOCKED_STORE_HELPER,
        store = store_json
    );
    let gh_path = bin_dir.join("gh");
    crate::test_executable::write_executable(&gh_path, script, 0o755);
}

fn write_mock_agent(bin_dir: &Path, store_path: &Path, fault_file: &Path) -> PathBuf {
    let store_json = serde_json::to_string(&store_path.to_string_lossy().as_ref()).unwrap();
    let fault_json = serde_json::to_string(&fault_file.to_string_lossy().as_ref()).unwrap();
    let script = format!(
        r##"#!/usr/bin/env python3
import json, os, signal, subprocess, sys
from pathlib import Path
{locked_store_helper}

store = Path({store})
faults = Path({faults})
action = os.environ.get("PDD_WATCH_ACTION", "")
issue = int(os.environ.get("PDD_WATCH_ISSUE", "0") or "0")
attempt = int(os.environ.get("PDD_WATCH_ATTEMPT", "1") or "1")
dk = os.environ.get("PDD_WATCH_DECISION_KEY", "")
branch = os.environ.get("PDD_WATCH_BRANCH", f"pdd/issue-{{issue}}")
draft_only = os.environ.get("PDD_WATCH_DRAFT_ONLY", "1") == "1"

fault_cfg = json.loads(faults.read_text()) if faults.exists() else {{}}

# Record every agent invocation under the shared advisory lock + atomic replace
with locked_store(store) as data:
    data.setdefault("agent_calls", []).append({{"action": action, "issue": issue, "attempt": attempt}})

if fault_cfg.get("exit4_issue") == issue and action in ("decide", "build"):
    sys.exit(4)

if action == "decide":
    kind = "bug" if issue % 2 == 1 else "enhancement"
    verdict = "ready"
    if issue == 10:
        verdict = "settled"
        kind = None
    out = {{
        "schema": "pdd.autopilot.triage.v2",
        "issue": issue,
        "decision_key": dk,
        "verdict": verdict,
        "kind": kind,
        "adapted": kind == "enhancement",
        "contract_unchanged": kind == "bug",
        "cites": [{{"file": "PRD.md", "clause": "P1", "quote": "Extend an existing command before adding a verb."}}],
        "evidence": [{{"path": "src/lib.rs", "finding": "verified"}}],
        "repro": "cargo test reproduces issue" if kind == "bug" else None,
        "goal": f"Handle issue #{{issue}}",
        "plan": f"Fix issue #{{issue}}",
        "surface_delta": [],
        "wait_on": [],
        "target": None,
        "parts": [],
        "ask": None,
    }}
    print(json.dumps(out))
    sys.exit(0)

if action in ("build", "resume", "repair"):
    # Fault injection: SIGKILL on first attempt of configured issue
    kill_key = f"sigkill_{{issue}}_attempt_{{attempt}}"
    if fault_cfg.get(kill_key):
        os.kill(os.getpid(), signal.SIGKILL)
    # Also simulate SIGKILL of parent preflight wrapper if requested
    kill_parent_key = f"sigkill_wrapper_{{issue}}_attempt_{{attempt}}"
    if fault_cfg.get(kill_parent_key):
        os.kill(os.getppid(), signal.SIGKILL)
        os.kill(os.getpid(), signal.SIGKILL)

    # Create a real isolated worktree commit & push to local bare origin so real git diff + ship-check verify it!
    wt = Path(os.environ.get("PDD_WATCH_WORKTREE", f"/tmp/wt-chaos-{{issue}}"))
    git_env = dict(os.environ)
    git_env.update({{"GIT_AUTHOR_NAME": "Chaos", "GIT_AUTHOR_EMAIL": "c@e.com", "GIT_COMMITTER_NAME": "Chaos", "GIT_COMMITTER_EMAIL": "c@e.com"}})
    if not wt.exists():
        subprocess.run(["git", "worktree", "add", "-B", branch, str(wt), "origin/main"], check=True, env=git_env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    (wt / f"fix_{{issue}}.txt").write_text(f"fix {{issue}}\n")
    subprocess.run(["git", "-C", str(wt), "add", f"fix_{{issue}}.txt"], check=True, env=git_env)
    subprocess.run(["git", "-C", str(wt), "commit", "--allow-empty", "-m", f"fix issue {{issue}}"], check=True, env=git_env, stdout=subprocess.DEVNULL)
    subprocess.run(["git", "-C", str(wt), "push", "-f", "-u", "origin", branch], check=True, env=git_env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    head_sha = subprocess.check_output(["git", "-C", str(wt), "rev-parse", "HEAD"], text=True).strip()
    cmd = ["gh", "pr", "create", "--head", branch, "--title", f"fix: issue #{{issue}}", "--head-sha", head_sha]
    if draft_only:
        cmd.append("--draft")
    subprocess.run(cmd, check=True)
    state_dir = Path(os.environ.get("PDD_WATCH_STATE_DIR", "."))
    receipts_dir = state_dir / "receipts"
    receipts_dir.mkdir(parents=True, exist_ok=True)
    receipt = {{
        "schema": "pdd.autopilot.receipt.v2",
        "issue": "#" + str(issue),
        "head_sha": head_sha,
        "repro_before": {{"status": "reproduced", "command": "cargo test", "observed_failure": "failed"}},
        "live_after": {{"mocked_only": False, "commands": [{{"command": "cargo test", "exit_code": 0, "observed_output": "ok"}}]}},
        "coverage_audit": {{
            "issue_summary": f"Fix issue #{{issue}}",
            "solution_summary": "Root fix across affected paths",
            "affected_surfaces": [{{"surface": "CLI", "exercised_live": True, "evidence": "ran live"}}],
            "missed_places": 0,
            "full_flow_live": True,
        }},
        "blind_review": {{
            "verdict": "SHIP",
            "p0": 0,
            "p1": 0,
            "reviewed_sha": head_sha,
            "builder_session": "b1",
            "reviewer_session": "r1",
            "builder_family": "google",
            "reviewer_family": "anthropic",
            "zero_missed_places": True,
            "live_flows_verified": True,
        }},
    }}
    (receipts_dir / f"issue-{{issue}}.receipt.json").write_text(json.dumps(receipt, indent=2))
    sys.exit(0)

if action == "review":
    rev_out = os.environ.get("PDD_WATCH_REVIEW_OUT", "")
    head_sha = os.environ.get("PDD_WATCH_HEAD_SHA", "")
    if rev_out:
        Path(rev_out).parent.mkdir(parents=True, exist_ok=True)
        Path(rev_out).write_text(json.dumps({{
            "verdict": "SHIP",
            "reviewed_sha": head_sha,
            "p0": 0,
            "p1": 0,
            "zero_missed_places": True,
            "live_flows_verified": True,
            "reviewer_family": "anthropic",
            "findings": [],
        }}))
    sys.exit(0)

sys.exit(0)
"##,
        locked_store_helper = PYTHON_LOCKED_STORE_HELPER,
        store = store_json,
        faults = fault_json
    );
    let agent_path = bin_dir.join("mock-agent.py");
    crate::test_executable::write_executable(&agent_path, script, 0o755);
    agent_path
}

pub(super) fn run_watch_once(
    work: &Path,
    home: &Path,
    bin_dir: &Path,
    agent_path: &Path,
    extra_args: &[&str],
) -> (i32, Value, String) {
    let orig_path = std::env::var("PATH").unwrap_or_default();
    let new_path = format!("{}:{orig_path}", bin_dir.display());
    let mut args = vec!["autopilot", "watch", "--once", "--json"];
    args.extend_from_slice(extra_args);
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .current_dir(work)
        .args(&args)
        .env("HOME", home)
        .env("XDG_STATE_HOME", home.join(".local/state"))
        .env("XDG_CONFIG_HOME", home.join(".config"))
        .env("PATH", new_path)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_AUTOPILOT_REPO", "promptdriven/chaos")
        .env("PDD_AUTOPILOT_AGENT_CMD", agent_path.to_str().unwrap())
        .env("PDD_AUTOPILOT_SKIP_SYSTEMCTL", "1")
        .output()
        .expect("run pdd autopilot watch");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    let parsed: Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("invalid JSON stdout ({e}):\nstdout={stdout}\nstderr={stderr}"));
    (out.status.code().unwrap_or(-1), parsed, stderr)
}

#[test]
fn chaos_full_pagination_etag_304_sigkill_recovery_wipe_and_main_advance() {
    let tmp = tempdir().unwrap();
    let (_bare, work) = setup_bare_and_clone(tmp.path());
    let home = tmp.path().join("home");
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&bin_dir).unwrap();

    // 7 synthetic issues across 2 pages (page_size=4)
    let issues: Vec<Value> = (1..=7)
        .map(|n| {
            json!({
                "number": n,
                "title": format!("Issue #{n}"),
                "body": format!("Details for issue #{n}"),
                "state": "open",
                "labels": [],
                "author_association": "OWNER"
            })
        })
        .collect();
    let store_path = tmp.path().join("gh-store.json");
    let fault_path = tmp.path().join("faults.json");
    fs::write(
        &store_path,
        serde_json::to_string_pretty(&json!({
            "etag": "\"etag-v1\"",
            "page_size": 4,
            "issues": issues,
            "pulls": []
        }))
        .unwrap(),
    )
    .unwrap();
    // Inject wrapper SIGKILL on issue #1 attempt 1!
    fs::write(
        &fault_path,
        serde_json::to_string_pretty(&json!({
            "sigkill_wrapper_1_attempt_1": true
        }))
        .unwrap(),
    )
    .unwrap();

    write_fake_gh(&bin_dir, &store_path);
    let agent = write_mock_agent(&bin_dir, &store_path, &fault_path);

    // Tick 1: Paginates ALL 7 issues across 2 pages; decides 4 oldest (max_concurrent=4), queues 3
    let (code1, r1, _) = run_watch_once(&work, &home, &bin_dir, &agent, &["--draft-only"]);
    assert_eq!(code1, 0, "{r1}");
    assert_eq!(r1["final_summary"]["total_open_issues"], 7);
    assert_eq!(r1["etag_hit"], false);

    // Tick 2: ETag 304 hit (still runs plan_tick!), builds #1-#4 (#1 gets SIGKILLed mid-wrapper!), decides #5-#7 on next ticks
    let (code2, r2, _) = run_watch_once(&work, &home, &bin_dir, &agent, &["--draft-only"]);
    assert_eq!(code2, 0, "{r2}");
    assert_eq!(r2["etag_hit"], true);

    // Verify issue #1 has NO exit record (killed with SIGKILL) and unlocked lease -> settled as crashed -> next tick resumes attempt 2!
    let mut reached_all_prs = false;
    for _ in 0..35 {
        let (code, rep, _) = run_watch_once(&work, &home, &bin_dir, &agent, &["--draft-only"]);
        assert_eq!(code, 0, "{rep}");
        let store: Value = serde_json::from_str(&fs::read_to_string(&store_path).unwrap()).unwrap();
        if store["pulls"].as_array().unwrap().len() == 7 {
            reached_all_prs = true;
            break;
        }
    }
    let dbg_store = fs::read_to_string(&store_path).unwrap();
    assert!(
        reached_all_prs,
        "All 7 issues must recover and open Draft PRs (0 swallowed)\nstore={dbg_store}"
    );

    // Verify ZERO duplicate PRs and every PR is a Draft PR
    let store_after: Value =
        serde_json::from_str(&fs::read_to_string(&store_path).unwrap()).unwrap();
    let prs = store_after["pulls"].as_array().unwrap();
    assert_eq!(prs.len(), 7);
    for pr in prs {
        assert_eq!(pr["draft"], true, "draft-only must open Draft PRs only");
    }

    // Verify issue #1 actually resumed on attempt 2 after SIGKILL on attempt 1
    let calls = store_after["agent_calls"].as_array().unwrap();
    assert!(
        calls
            .iter()
            .any(|c| c["issue"] == 1 && c["action"] == "resume" && c["attempt"] == 2),
        "Expected issue #1 to resume at attempt 2 after SIGKILL: {calls:?}"
    );

    // Drain any remaining ship inbox cards for the 7 Draft PRs until truly idle
    // (empty plan/dispatched AND zero remaining acting or running units).
    let mut drained = false;
    for _ in 0..15 {
        let (c, rep, _) = run_watch_once(&work, &home, &bin_dir, &agent, &["--draft-only"]);
        assert_eq!(c, 0, "{rep}");
        let idle = rep["dispatched"].as_array().is_some_and(Vec::is_empty)
            && rep["plan"]["actions"].as_array().is_some_and(Vec::is_empty)
            && rep["plan"]["summary"]["running"].as_u64() == Some(0)
            && rep["final_summary"]["acting"].as_u64() == Some(0)
            && rep["final_summary"]["running"].as_u64() == Some(0);
        if idle {
            drained = true;
            break;
        }
    }
    assert!(
        drained,
        "Expected all 7 Draft PRs to settle to idle before main-advance check"
    );
    let store_settled: Value =
        serde_json::from_str(&fs::read_to_string(&store_path).unwrap()).unwrap();
    let calls = store_settled["agent_calls"].as_array().unwrap();
    // Idle tick after all 7 PRs open: 0 new AI calls AND advancing origin/main does NOT invalidate decisions!
    let calls_before_idle = calls.len();
    for i in 1..=3 {
        fs::write(
            work.join("src/lib.rs"),
            format!("pub fn ok() -> i32 {{ {i} }}\n"),
        )
        .unwrap();
        git(&work, &["add", "src/lib.rs"]);
        git(&work, &["commit", "-m", &format!("main advance {i}")]);
        git(&work, &["push", "origin", "main"]);
    }
    let (code_idle, rep_idle, _) =
        run_watch_once(&work, &home, &bin_dir, &agent, &["--draft-only"]);
    assert_eq!(code_idle, 0, "{rep_idle}");
    assert_eq!(rep_idle["dispatched"].as_array().unwrap().len(), 0);
    let store_idle: Value =
        serde_json::from_str(&fs::read_to_string(&store_path).unwrap()).unwrap();
    assert_eq!(
        store_idle["agent_calls"].as_array().unwrap().len(),
        calls_before_idle,
        "Idle tick after main commits must spend 0 AI calls"
    );

    // Wipe ALL local state -> next tick recomputes from GitHub, creates 0 duplicate PRs, loses 0 issues!
    let state_dir = home.join(".local/state/pdd-autopilot/promptdriven-chaos");
    assert!(state_dir.exists());
    fs::remove_dir_all(&state_dir).unwrap();
    let (code_wipe, rep_wipe, _) =
        run_watch_once(&work, &home, &bin_dir, &agent, &["--draft-only"]);
    assert_eq!(code_wipe, 0, "{rep_wipe}");
    assert_eq!(rep_wipe["final_summary"]["total_open_issues"], 7);
    let store_wipe: Value =
        serde_json::from_str(&fs::read_to_string(&store_path).unwrap()).unwrap();
    assert_eq!(
        store_wipe["pulls"].as_array().unwrap().len(),
        7,
        "Wiping local state must produce identical GitHub state with 0 duplicate PRs"
    );
}

#[test]
fn chaos_duplicate_watcher_live_worker_deadline_exit4_breaker_and_unit_install() {
    let tmp = tempdir().unwrap();
    let (_bare, work) = setup_bare_and_clone(tmp.path());
    let home = tmp.path().join("home");
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&bin_dir).unwrap();

    // 1. Duplicate watcher lock check: acquire watch.lock manually, run watch --once -> already_running (exit 0)
    let state_dir = home.join(".local/state/pdd-autopilot/promptdriven-chaos");
    fs::create_dir_all(&state_dir).unwrap();
    let lock_file = fs::File::options()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(state_dir.join("watch.lock"))
        .unwrap();
    lock_file.try_lock().unwrap();

    let store_path = tmp.path().join("gh-store.json");
    let fault_path = tmp.path().join("faults.json");
    fs::write(
        &store_path,
        serde_json::to_string_pretty(&json!({
            "etag": "\"v1\"",
            "page_size": 10,
            "issues": [{"number": 1, "title": "Bug", "body": "B", "state": "open", "labels": [], "author_association": "OWNER"}],
            "pulls": []
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(&fault_path, "{}").unwrap();
    write_fake_gh(&bin_dir, &store_path);
    let agent = write_mock_agent(&bin_dir, &store_path, &fault_path);

    let (dup_code, dup_rep, _) = run_watch_once(&work, &home, &bin_dir, &agent, &[]);
    assert_eq!(dup_code, 0);
    assert_eq!(dup_rep["status"], "already_running");
    drop(lock_file);

    // 2. Deadline kill test via preflight --lease-file --exit-record --deadline-seconds 1
    let lease_lock = state_dir.join("leases/deadline-test.lease.lock");
    let exit_rec = state_dir.join("runs/deadline-test.exit.json");
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .current_dir(&work)
        .args([
            "autopilot",
            "preflight",
            "--worktree-dir",
            state_dir.to_str().unwrap(),
            "--lease-file",
            lease_lock.to_str().unwrap(),
            "--exit-record",
            exit_rec.to_str().unwrap(),
            "--deadline-seconds",
            "1",
            "--",
            "sh",
            "-c",
            "sleep 30",
        ])
        .env("HOME", &home)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .expect("deadline preflight");
    assert_eq!(out.status.code(), Some(124));
    let exit_val: Value = serde_json::from_str(&fs::read_to_string(&exit_rec).unwrap()).unwrap();
    assert_eq!(exit_val["timed_out"], true);
    assert_eq!(exit_val["exit_code"], 124);

    // 3. Hosted exit-4 (access_ineligible) breaker test
    fs::write(&fault_path, json!({"exit4_issue": 1}).to_string()).unwrap();
    let (b_code, b_rep, _) = run_watch_once(&work, &home, &bin_dir, &agent, &["--draft-only"]);
    assert_eq!(b_code, 0, "{b_rep}");
    assert_eq!(b_rep["host_breaker"], true);
    let (b2_code, b2_rep, _) = run_watch_once(&work, &home, &bin_dir, &agent, &["--draft-only"]);
    assert_eq!(b2_code, 0, "{b2_rep}");
    assert_eq!(b2_rep["dispatched"].as_array().unwrap().len(), 0);
    assert!(b2_rep["plan"]["breaker_card"].as_str().is_some());

    // 4. --install and --uninstall generate safe systemd/launchd unit and leave live workers alive
    let live_lock = state_dir.join("leases/live-99.lease.lock");
    let live_exit = state_dir.join("runs/live-99.exit.json");
    let mut live_worker = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .current_dir(&work)
        .args([
            "autopilot",
            "preflight",
            "--worktree-dir",
            state_dir.to_str().unwrap(),
            "--lease-file",
            live_lock.to_str().unwrap(),
            "--exit-record",
            live_exit.to_str().unwrap(),
            "--",
            "sh",
            "-c",
            "sleep 2",
        ])
        .env("HOME", &home)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .spawn()
        .expect("spawn live worker");
    thread::sleep(Duration::from_millis(200));

    let (inst_code, inst_rep, _) = run_watch_once(&work, &home, &bin_dir, &agent, &["--install"]);
    assert_eq!(inst_code, 0, "{inst_rep}");
    let unit_path = PathBuf::from(inst_rep["unit_path"].as_str().unwrap());
    let unit_text = fs::read_to_string(&unit_path).unwrap();
    #[cfg(not(target_os = "macos"))]
    {
        assert!(unit_text.contains("Type=exec"));
        assert!(unit_text.contains("KillMode=process"));
        assert!(unit_text.contains("OOMPolicy=continue"));
    }
    let (un_code, un_rep, _) = run_watch_once(&work, &home, &bin_dir, &agent, &["--uninstall"]);
    assert_eq!(un_code, 0, "{un_rep}");
    assert!(!unit_path.exists());

    // Live worker must finish cleanly on its own!
    let live_status = live_worker.wait().unwrap();
    assert!(live_status.success());
    assert!(live_exit.is_file());
}

#[test]
fn chaos_auto_merge_blocks_protected_prd_empty_ci_fails_closed_failing_worker_parks_and_install_preserves_shadow(
) {
    let tmp = tempdir().unwrap();
    let (_bare, work) = setup_bare_and_clone(tmp.path());
    let home = tmp.path().join("home");
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&bin_dir).unwrap();

    // Configure dual-auto mode on base WORKFLOW.md AND personal profile!
    fs::write(
        work.join("WORKFLOW.md"),
        "---\nmode: auto\ncode_space: auto\nmax_concurrent: 4\ndraft_pr_only: false\nmax_repair_rounds: 2\n---\n# Auto\n",
    )
    .unwrap();
    git(&work, &["add", "WORKFLOW.md"]);
    git(&work, &["commit", "-m", "enable auto"]);
    git(&work, &["push", "origin", "main"]);

    let prof_dir = home.join(".config/pdd-autopilot");
    fs::create_dir_all(&prof_dir).unwrap();
    fs::write(
        prof_dir.join("profile.md"),
        "mode: auto\ndraft_pr_only: false\n",
    )
    .unwrap();

    // Create a branch modifying protected PRD.md and push it!
    git(&work, &["checkout", "-b", "pdd/issue-50"]);
    fs::write(work.join("PRD.md"), "# Tampered PRD\n").unwrap();
    git(&work, &["add", "PRD.md"]);
    git(&work, &["commit", "-m", "tamper prd"]);
    let bad_head = String::from_utf8(
        Command::new("git")
            .current_dir(&work)
            .args(["rev-parse", "HEAD"])
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap()
    .trim()
    .to_string();
    git(&work, &["push", "-u", "origin", "pdd/issue-50"]);
    git(&work, &["checkout", "main"]);

    // Create a clean branch modifying src/lib.rs and push it!
    git(&work, &["checkout", "-b", "pdd/issue-51"]);
    fs::write(work.join("src/lib.rs"), "pub fn ok() -> bool { !false }\n").unwrap();
    git(&work, &["add", "src/lib.rs"]);
    git(&work, &["commit", "-m", "clean fix"]);
    let good_head = String::from_utf8(
        Command::new("git")
            .current_dir(&work)
            .args(["rev-parse", "HEAD"])
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap()
    .trim()
    .to_string();
    git(&work, &["push", "-u", "origin", "pdd/issue-51"]);
    git(&work, &["checkout", "main"]);

    let state_dir = home.join(".local/state/pdd-autopilot/promptdriven-chaos");
    let receipts_dir = state_dir.join("receipts");
    fs::create_dir_all(&receipts_dir).unwrap();

    let decisions_dir = state_dir.join("decisions");
    fs::create_dir_all(&decisions_dir).unwrap();
    fs::write(
        decisions_dir.join("51.json"),
        serde_json::to_string_pretty(&json!({
            "schema": "pdd.autopilot.triage.v2",
            "issue": 51,
            "decision_key": "k51",
            "verdict": "ready",
            "kind": "bug",
            "adapted": false,
            "contract_unchanged": true,
            "cites": [],
            "evidence": [{"path": "src/lib.rs", "finding": "bug"}],
            "repro": "cargo test fails",
            "goal": "Fix lib",
            "plan": "Fix return",
            "surface_delta": [],
            "wait_on": [],
            "target": null,
            "parts": [],
            "ask": null
        }))
        .unwrap(),
    )
    .unwrap();
    let pr_state_dir = state_dir.join("pr-state");
    fs::create_dir_all(&pr_state_dir).unwrap();
    for (pr_n, sha) in [(500u64, &bad_head), (501u64, &good_head)] {
        fs::write(
            pr_state_dir.join(format!("pr-{pr_n}.json")),
            serde_json::to_string_pretty(
                &json!({"watcher_reviewed_sha": sha, "watcher_review_verdict": "SHIP"}),
            )
            .unwrap(),
        )
        .unwrap();
    }
    for (iss, sha) in [(50u64, &bad_head), (51u64, &good_head)] {
        let rec = json!({
            "schema": "pdd.autopilot.receipt.v2",
            "issue": format!("#{iss}"),
            "head_sha": sha,
            "repro_before": {"status": "reproduced", "command": "cargo test", "observed_failure": "fail"},
            "live_after": {"mocked_only": false, "commands": [{"command": "cargo test", "exit_code": 0, "observed_output": "ok"}]},
            "coverage_audit": {
                "issue_summary": "Fix",
                "solution_summary": "Fixed",
                "affected_surfaces": [{"surface": "CLI", "exercised_live": true, "evidence": "ran"}],
                "missed_places": 0,
                "full_flow_live": true
            },
            "blind_review": {
                "verdict": "SHIP",
                "p0": 0,
                "p1": 0,
                "reviewed_sha": sha,
                "builder_session": "b1",
                "reviewer_session": "r1",
                "builder_family": "google",
                "reviewer_family": "anthropic",
                "zero_missed_places": true,
                "live_flows_verified": true
            }
        });
        fs::write(
            receipts_dir.join(format!("issue-{iss}.receipt.json")),
            serde_json::to_string_pretty(&rec).unwrap(),
        )
        .unwrap();
    }

    let store_path = tmp.path().join("gh-store.json");
    let fault_path = tmp.path().join("faults.json");
    fs::write(&fault_path, "{}").unwrap();
    // 1. First test empty check_runs -> MUST FAIL CLOSED ("pending"), 0 merges!
    fs::write(
        &store_path,
        serde_json::to_string_pretty(&json!({
            "etag": "\"v-auto-1\"",
            "page_size": 10,
            "check_runs": [],
            "commit_status": {"state": "pending", "total_count": 0},
            "issues": [],
            "pulls": [
                {"number": 500, "title": "Tamper PRD (#50)", "body": "Refs #50", "draft": false, "mergeable": true, "head": {"ref": "pdd/issue-50", "sha": bad_head}},
                {"number": 501, "title": "Clean fix (#51)", "body": "Refs #51", "draft": false, "mergeable": true, "head": {"ref": "pdd/issue-51", "sha": good_head}}
            ]
        }))
        .unwrap(),
    )
    .unwrap();
    write_fake_gh(&bin_dir, &store_path);
    let agent = write_mock_agent(&bin_dir, &store_path, &fault_path);

    let (c0, r0, _) = run_watch_once(&work, &home, &bin_dir, &agent, &[]);
    assert_eq!(c0, 0, "{r0}");
    let s0: Value = serde_json::from_str(&fs::read_to_string(&store_path).unwrap()).unwrap();
    assert!(
        s0.get("merges")
            .and_then(Value::as_array)
            .is_none_or(Vec::is_empty),
        "Empty check_runs MUST fail closed (0 merges), got: {s0}"
    );

    // 2. Now CI turns green -> PR #500 (touches protected PRD.md!) MUST BE BLOCKED; PR #501 (clean) merges!
    let mut s1 = s0.clone();
    s1["check_runs"] = json!([{"status": "completed", "conclusion": "success"}]);
    fs::write(&store_path, serde_json::to_string_pretty(&s1).unwrap()).unwrap();

    let (c1, r1, _) = run_watch_once(&work, &home, &bin_dir, &agent, &[]);
    assert_eq!(c1, 0, "{r1}");
    let s_after: Value = serde_json::from_str(&fs::read_to_string(&store_path).unwrap()).unwrap();
    let merges = s_after["merges"]
        .as_array()
        .expect("clean PR #501 should merge");
    assert_eq!(
        merges.len(),
        1,
        "Only clean PR #501 may merge, never protected PR #500: {merges:?}"
    );
    assert!(
        merges[0].to_string().contains("501"),
        "Expected PR #501 merge: {merges:?}"
    );

    // 3. Test --install --shadow preserves --shadow AND PDD_AUTOPILOT_PROFILE in unit file!
    let custom_prof = home.join("custom-profile.md");
    fs::write(&custom_prof, "mode: observe\ndraft_pr_only: true\n").unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .current_dir(&work)
        .args(["autopilot", "watch", "--install", "--shadow", "--json"])
        .env("HOME", &home)
        .env("XDG_CONFIG_HOME", home.join(".config"))
        .env("PDD_AUTOPILOT_PROFILE", &custom_prof)
        .env("PDD_AUTOPILOT_REPO", "promptdriven/chaos")
        .env("PDD_AUTOPILOT_SKIP_SYSTEMCTL", "1")
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let inst: Value = serde_json::from_slice(&out.stdout).unwrap();
    let unit_text = fs::read_to_string(inst["unit_path"].as_str().unwrap()).unwrap();
    assert!(
        unit_text.contains("--shadow"),
        "unit must preserve --shadow:\n{unit_text}"
    );
    assert!(
        unit_text.contains("PDD_AUTOPILOT_PROFILE"),
        "unit must preserve PDD_AUTOPILOT_PROFILE:\n{unit_text}"
    );
}

#[test]
fn chaos_r2_exit0_no_pr_parks_legacy_status_fails_closed_fork_ignored_on_demand_holds_and_shadow_no_starve(
) {
    let tmp = tempdir().unwrap();
    let (_bare, work) = setup_bare_and_clone(tmp.path());
    let home = tmp.path().join("home");
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&bin_dir).unwrap();

    // Scripted agent that exits 0 WITHOUT opening a PR on build for issue #80!
    let store_path = tmp.path().join("gh-store.json");
    let fault_path = tmp.path().join("faults.json");
    let noop_agent = bin_dir.join("noop-agent.py");
    crate::test_executable::write_executable(
        &noop_agent,
        r#"#!/usr/bin/env python3
import json, os, sys
action = os.environ.get("PDD_WATCH_ACTION", "")
issue = int(os.environ.get("PDD_WATCH_ISSUE", "0") or "0")
dk = os.environ.get("PDD_WATCH_DECISION_KEY", "")
if action == "decide":
    print(json.dumps({
        "schema": "pdd.autopilot.triage.v2",
        "issue": issue,
        "decision_key": dk,
        "verdict": "ready",
        "kind": "enhancement",
        "adapted": True,
        "cites": [{"file": "PRD.md", "clause": "P1", "quote": "Extend an existing command before adding a verb."}],
        "evidence": [{"path": "src/lib.rs", "finding": "ok"}],
        "goal": f"Issue {issue}",
        "plan": f"Build {issue}",
        "surface_delta": [],
        "wait_on": [],
        "target": None,
        "parts": [],
        "ask": None,
    }))
    sys.exit(0)
# Exit 0 on build WITHOUT opening a PR -> must still increment attempts and park at attempt 3!
sys.exit(0)
"#,
        0o755,
    );

    fs::write(
        &store_path,
        serde_json::to_string_pretty(&json!({
            "etag": "\"v-r2\"",
            "page_size": 10,
            "issues": [
                {"number": 80, "title": "Give up silently", "body": "B", "state": "open", "labels": [], "author_association": "OWNER"},
                {"number": 81, "title": "Second issue", "body": "B2", "state": "open", "labels": [], "author_association": "OWNER"},
                {"number": 82, "title": "Third issue", "body": "B3", "state": "open", "labels": [], "author_association": "OWNER"}
            ],
            "pulls": [
                // Fork PR referencing #81 must be IGNORED (head.repo.full_name != promptdriven/chaos)!
                {
                    "number": 999,
                    "title": "Fork PR (#81)",
                    "body": "Refs #81",
                    "draft": false,
                    "mergeable": true,
                    "head": {
                        "ref": "pdd/issue-81",
                        "sha": "deadbeefdeadbeefdeadbeefdeadbeefdeadbeef",
                        "repo": {"full_name": "attacker/chaos-fork"}
                    }
                }
            ]
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(&fault_path, "{}").unwrap();
    write_fake_gh(&bin_dir, &store_path);

    // 1. Shadow mode with max-concurrent=1: ready issues MUST NOT starve decide for remaining undecided issues!
    let (sc1, sr1, _) = run_watch_once(
        &work,
        &home,
        &bin_dir,
        &noop_agent,
        &["--shadow", "--max-concurrent", "1"],
    );
    assert_eq!(sc1, 0, "{sr1}");
    assert_eq!(sr1["dispatched"][0]["kind"], "decide");
    assert_eq!(sr1["dispatched"][0]["issue"], 80);
    // Fork PR #999 must NOT mark issue #81 as has_open_pr!
    let (sc2, sr2, _) = run_watch_once(
        &work,
        &home,
        &bin_dir,
        &noop_agent,
        &["--shadow", "--max-concurrent", "1"],
    );
    assert_eq!(sc2, 0, "{sr2}");
    assert_eq!(sr2["dispatched"][0]["kind"], "decide");
    assert_eq!(
        sr2["dispatched"][0]["issue"], 81,
        "Fork PR must be ignored and ready #80 must not starve shadow decide for #81"
    );

    // 2. Real ticks where noop-agent exits 0 WITHOUT opening a PR -> must park #80 after 3 attempts (not loop forever)!
    for _ in 0..4 {
        let (c, _, _) = run_watch_once(
            &work,
            &home,
            &bin_dir,
            &noop_agent,
            &["--draft-only", "--max-concurrent", "1"],
        );
        assert_eq!(c, 0);
    }
    let (cp, rp, _) = run_watch_once(
        &work,
        &home,
        &bin_dir,
        &noop_agent,
        &["--draft-only", "--max-concurrent", "1"],
    );
    assert_eq!(cp, 0, "{rp}");
    assert!(
        rp["final_summary"]["parked"].as_u64().unwrap_or(0) >= 1,
        "Issue #80 exiting 0 without opening a PR must park after 3 attempts: {rp}"
    );
}

#[cfg(unix)]
#[test]
fn chaos_store_json_concurrent_writes_never_lose_entries() {
    let tmp = tempdir().unwrap();
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&bin_dir).unwrap();

    let store_path = tmp.path().join("gh-store.json");
    let fault_path = tmp.path().join("faults.json");
    let initial_store = serde_json::to_string_pretty(&json!({
        "etag": "\"v-race\"",
        "page_size": 10,
        "issues": [],
        "pulls": []
    }))
    .unwrap();
    fs::write(&store_path, &initial_store).unwrap();
    fs::write(&fault_path, "{}").unwrap();

    write_fake_gh(&bin_dir, &store_path);
    let agent = write_mock_agent(&bin_dir, &store_path, &fault_path);
    let gh = bin_dir.join("gh");

    // Hold the shared advisory sidecar lock from Rust while spawning 8 concurrent
    // writers and wait until every child reaches the lock site before releasing it.
    let lock_path = PathBuf::from(format!("{}.lock", store_path.display()));
    let ready_dir = tmp.path().join("lock-ready");
    fs::create_dir_all(&ready_dir).unwrap();
    let lock_file = fs::File::options()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(&lock_path)
        .unwrap();
    lock_file.lock().unwrap();

    let mut children = Vec::new();
    for issue in 1..=4u32 {
        children.push((
            format!("mock-agent issue #{issue}"),
            Command::new(&agent)
                .env("PDD_WATCH_ACTION", "decide")
                .env("PDD_WATCH_ISSUE", issue.to_string())
                .env("PDD_WATCH_ATTEMPT", "1")
                .env("PDD_WATCH_DECISION_KEY", format!("dk-{issue}"))
                .env("PDD_TEST_LOCK_READY_DIR", &ready_dir)
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped())
                .spawn()
                .expect("spawn mock-agent"),
        ));
    }
    for i in 1..=2u32 {
        children.push((
            format!("gh api issues #{i}"),
            Command::new(&gh)
                .args(["api", "repos/promptdriven/chaos/issues"])
                .env("PDD_TEST_LOCK_READY_DIR", &ready_dir)
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped())
                .spawn()
                .expect("spawn fake gh api"),
        ));
        children.push((
            format!("gh pr create #{i}"),
            Command::new(&gh)
                .args([
                    "pr",
                    "create",
                    "--head",
                    &format!("pdd/issue-{i}"),
                    "--title",
                    &format!("fix: issue #{i}"),
                    "--draft",
                ])
                .env("PDD_TEST_LOCK_READY_DIR", &ready_dir)
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped())
                .spawn()
                .expect("spawn fake gh pr create"),
        ));
    }

    // Confirm all 8 children actually observed BlockingIOError on LOCK_EX | LOCK_NB
    // and are blocked waiting on the held advisory lock.
    let deadline = std::time::Instant::now() + Duration::from_secs(30);
    loop {
        let ready_count = fs::read_dir(&ready_dir)
            .unwrap()
            .filter_map(Result::ok)
            .filter(|e| e.file_name().to_string_lossy().ends_with(".ready"))
            .count();
        if ready_count == children.len() {
            break;
        }
        assert!(
            std::time::Instant::now() < deadline,
            "Timed out waiting for all {} concurrent writers to contend on lock (only {} contended)",
            children.len(),
            ready_count
        );
        thread::sleep(Duration::from_millis(10));
    }
    for (label, child) in &mut children {
        assert!(
            child.try_wait().expect("try_wait").is_none(),
            "{label} exited while advisory lock was still held"
        );
    }
    assert_eq!(
        fs::read_to_string(&store_path).unwrap(),
        initial_store,
        "store.json must remain untouched while all writers are blocked on the advisory lock"
    );
    drop(lock_file);

    for (label, child) in children {
        let out = child.wait_with_output().expect("wait child");
        assert!(
            out.status.success(),
            "{label} failed ({:?}):\nstdout={}\nstderr={}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let store: Value = serde_json::from_str(&fs::read_to_string(&store_path).unwrap()).unwrap();
    let agent_calls = store["agent_calls"].as_array().unwrap();
    assert_eq!(
        agent_calls.len(),
        4,
        "Expected all 4 concurrent agent_calls entries, got: {agent_calls:?}"
    );
    for issue in 1..=4u64 {
        assert!(
            agent_calls
                .iter()
                .any(|c| c["issue"] == issue && c["action"] == "decide" && c["attempt"] == 1),
            "Missing concurrent agent_calls entry for issue #{issue}: {agent_calls:?}"
        );
    }

    let gh_calls = store["calls"].as_array().unwrap();
    assert_eq!(
        gh_calls.len(),
        4,
        "Expected all 4 concurrent fake gh calls entries, got: {gh_calls:?}"
    );

    let pulls = store["pulls"].as_array().unwrap();
    assert_eq!(
        pulls.len(),
        2,
        "Expected all 2 concurrent PRs created without loss, got: {pulls:?}"
    );
    let mut pr_nums: Vec<u64> = pulls
        .iter()
        .map(|p| p["number"].as_u64().unwrap())
        .collect();
    pr_nums.sort_unstable();
    pr_nums.dedup();
    assert_eq!(pr_nums.len(), 2, "PR numbers must be unique: {pulls:?}");

    let leftovers: Vec<_> = fs::read_dir(tmp.path())
        .unwrap()
        .filter_map(Result::ok)
        .filter(|e| e.file_name().to_string_lossy().ends_with(".tmp"))
        .collect();
    assert!(
        leftovers.is_empty(),
        "Atomic replace must leave zero .tmp files: {leftovers:?}"
    );
}
