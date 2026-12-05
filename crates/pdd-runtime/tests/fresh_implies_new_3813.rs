//! Rust parity tests for `#3813`:
//! - `--fresh` implies `--new` across Story / standalone `run_program_try` (never direct CLI)
//! - `programs/<hash>.json` writes `entry` + `app_map` for JS/Rust interop
//! - `--stop <PROMPT.md|app-map.json>` scans repo-scoped `programs/*.json` ahead of `repo_state.tries`

use pdd_runtime::client::auth::sha256_hex;
use pdd_runtime::client::state::{load_repo_state, save_repo_state};
use pdd_runtime::direct::program::{find_open_program_tries_for_target, program_meta_path};
use pdd_runtime::direct::{run_try, TryOptions};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::thread;
use tempfile::tempdir;

const STORY_TRY_ID: &str = "11111111-1111-4111-8111-111111111111";
const PROG_TRY_ID_1: &str = "22222222-2222-4222-8222-222222222222";
const PROG_TRY_ID_2: &str = "33333333-3333-4333-8333-333333333333";

fn init_git_repo(dir: &Path) {
    for args in [
        &["init", "-q"][..],
        &["config", "user.email", "test@example.com"][..],
        &["config", "user.name", "Test User"][..],
    ] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(dir)
            .status()
            .unwrap()
            .success());
    }
}

fn commit_all(dir: &Path) {
    for args in [&["add", "-A"][..], &["commit", "-q", "-m", "init"][..]] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(dir)
            .status()
            .unwrap()
            .success());
    }
}

fn write_repo(root: &Path) {
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();
    fs::write(
        root.join("prompts/counter.prompt.md"),
        "# Counter Screen\n\n## render\nRender `<main>0</main>`.\n\n## handle_event\nIncrement.\n",
    )
    .unwrap();
    fs::write(
        root.join("user_stories/counter.md"),
        "# Counter\n\nAs a user, I want a counter.\n\n## Acceptance criteria\n\n1. Renders 0.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/counter.json"),
        r#"{
  "story_path": "user_stories/counter.md",
  "entry_path": "prompts/counter.prompt.md",
  "steps": [
    {
      "step_id": "s1",
      "operation": "render",
      "input": { "state": {} },
      "checks": [["AC1", "result", "/state/count", "=", 0]]
    }
  ]
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("app-map.json"),
        r#"{
  "schema_version": "pdd.app-map.v1",
  "name": "Counter",
  "initial_screen": "main",
  "screens": [
    { "id": "main", "title": "Counter", "source": "operation", "prompt_path": "prompts/counter.prompt.md", "operation": "render" }
  ]
}
"#,
    )
    .unwrap();
}

type ReqLog = Arc<Mutex<Vec<(String, String, String)>>>;

fn spawn_mock_http<F>(max_requests: usize, handler: F) -> (String, ReqLog)
where
    F: Fn(&str, &str, &str, &str) -> (u16, String) + Send + Sync + 'static,
{
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let origin = format!("http://127.0.0.1:{port}");
    let origin_c = origin.clone();
    let log = Arc::new(Mutex::new(Vec::new()));
    let log_c = Arc::clone(&log);
    let h = Arc::new(handler);
    thread::spawn(move || {
        for _ in 0..max_requests {
            let Ok((mut stream, _)) = listener.accept() else {
                break;
            };
            let mut reader = BufReader::new(&stream);
            let mut line = String::new();
            if reader.read_line(&mut line).is_err() || line.trim().is_empty() {
                continue;
            }
            let parts: Vec<&str> = line.split_whitespace().collect();
            let method = parts.first().copied().unwrap_or("GET").to_string();
            let path = parts.get(1).copied().unwrap_or("/").to_string();
            let mut cl = 0usize;
            let mut hdr = String::new();
            while reader.read_line(&mut hdr).unwrap_or(0) > 0 {
                let t = hdr.trim();
                if t.is_empty() {
                    break;
                }
                if let Some((k, v)) = t.split_once(':') {
                    if k.trim().eq_ignore_ascii_case("content-length") {
                        cl = v.trim().parse().unwrap_or(0);
                    }
                }
                hdr.clear();
            }
            let mut body = vec![0u8; cl];
            if cl > 0 {
                let _ = reader.read_exact(&mut body);
            }
            drop(reader);
            let body_str = String::from_utf8_lossy(&body).into_owned();
            log_c
                .lock()
                .unwrap()
                .push((method.clone(), path.clone(), body_str.clone()));
            let (status, resp_body) = h(&method, &path, &body_str, &origin_c);
            let resp = format!(
                "HTTP/1.1 {status} OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                resp_body.len()
            );
            let _ = stream.write_all(resp.as_bytes());
            let _ = stream.flush();
        }
    });
    (origin, log)
}

#[test]
fn story_fresh_without_new_stops_prior_try_and_starts_fresh_session() {
    let tmp = tempdir().unwrap();
    let state_dir = tempdir().unwrap();
    init_git_repo(tmp.path());
    write_repo(tmp.path());
    commit_all(tmp.path());

    let real_root = fs::canonicalize(tmp.path()).unwrap();
    let (origin, log) = spawn_mock_http(8, |method, path, _body, origin| {
        if method == "GET" && path == "/v1/capacity" {
            return (200, json!({"ok": true}).to_string());
        }
        if method == "DELETE" {
            return (200, json!({"stopped": true}).to_string());
        }
        if method == "POST" && path == "/v1/try" {
            return (
                200,
                json!({
                    "state": "completed",
                    "result": {
                        "id": PROG_TRY_ID_2,
                        "url": format!("{origin}/s/fresh/")
                    }
                })
                .to_string(),
            );
        }
        (200, json!({"ok": true}).to_string())
    });

    // Seed an already-open Story Try.
    let mut rs = load_repo_state(state_dir.path(), &real_root);
    rs.tries.insert(
        "tests/counter.json".to_string(),
        json!({ "id": STORY_TRY_ID, "story": "counter", "prompt": "prompts/counter.prompt.md" }),
    );
    save_repo_state(state_dir.path(), &real_root, &rs).unwrap();

    let mut env = BTreeMap::new();
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state_dir.path().to_string_lossy().into_owned(),
    );
    env.insert("PDD_RUNTIME_URL".to_string(), origin);
    env.insert("GH_TOKEN".to_string(), "ghp_mocktoken123456".to_string());

    let opts = TryOptions {
        fresh: true,
        no_open: true,
        no_wait: true,
        ..TryOptions::default()
    };
    let rc = run_try(tmp.path(), &["counter".to_string()], &opts, &env);
    assert_eq!(rc, 0, "--fresh alone must replace open Story Try cleanly");

    let reqs = log.lock().unwrap();
    assert!(
        reqs.iter()
            .any(|(m, p, _)| m == "DELETE" && p == &format!("/v1/try/{STORY_TRY_ID}")),
        "expected DELETE /v1/try/{STORY_TRY_ID}, got: {reqs:?}"
    );
    assert!(
        reqs.iter()
            .any(|(m, p, body)| m == "POST" && p == "/v1/try" && body.contains("\"fresh\":true")),
        "expected POST /v1/try with fresh:true"
    );
}

#[test]
fn standalone_program_try_writes_entry_and_app_map_and_fresh_stops_prior() {
    let tmp = tempdir().unwrap();
    let state_dir = tempdir().unwrap();
    init_git_repo(tmp.path());
    write_repo(tmp.path());
    commit_all(tmp.path());

    let real_root = fs::canonicalize(tmp.path()).unwrap();
    let seq = Arc::new(Mutex::new(0u32));
    let seq_c = Arc::clone(&seq);
    let (origin, log) = spawn_mock_http(16, move |method, path, _body, origin| {
        if method == "GET" && path == "/v1/capacity" {
            return (200, json!({"ok": true}).to_string());
        }
        if method == "POST" && path == "/v1/lint" {
            return (
                200,
                json!({
                    "state": "passed",
                    "result": { "ok": true, "problems_complete": true, "problems": [] }
                })
                .to_string(),
            );
        }
        if method == "DELETE" {
            return (200, json!({"stopped": true}).to_string());
        }
        if method == "POST" && path == "/v1/try" {
            let mut n = seq_c.lock().unwrap();
            *n += 1;
            let sid = if *n == 1 {
                PROG_TRY_ID_1
            } else {
                PROG_TRY_ID_2
            };
            return (
                200,
                json!({
                    "state": "completed",
                    "result": { "id": sid, "url": format!("{origin}/s/{sid}/") }
                })
                .to_string(),
            );
        }
        (200, json!({"ok": true}).to_string())
    });

    let mut env = BTreeMap::new();
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state_dir.path().to_string_lossy().into_owned(),
    );
    env.insert("PDD_RUNTIME_URL".to_string(), origin);
    env.insert("GH_TOKEN".to_string(), "ghp_mocktoken123456".to_string());

    // 1. Open standalone program Try with --app-map app-map.json -> writes entry + app_map!
    let open_opts = TryOptions {
        page: true,
        no_open: true,
        no_wait: true,
        app_map: Some("app-map.json".to_string()),
        ..TryOptions::default()
    };
    assert_eq!(
        run_try(
            tmp.path(),
            &["prompts/counter.prompt.md".to_string()],
            &open_opts,
            &env
        ),
        0
    );

    let meta_path = program_meta_path(state_dir.path(), &real_root, "prompts/counter.prompt.md");
    let meta: Value = serde_json::from_str(&fs::read_to_string(&meta_path).unwrap()).unwrap();
    assert_eq!(meta["id"], PROG_TRY_ID_1);
    assert_eq!(meta["entry"], "prompts/counter.prompt.md");
    assert_eq!(meta["prompt"], "prompts/counter.prompt.md");
    assert_eq!(meta["app_map"], "app-map.json");

    // 2. Re-run with --fresh alone -> stops prior PROG_TRY_ID_1 and replaces with PROG_TRY_ID_2!
    let fresh_opts = TryOptions {
        page: true,
        fresh: true,
        no_open: true,
        no_wait: true,
        app_map: Some("app-map.json".to_string()),
        ..TryOptions::default()
    };
    assert_eq!(
        run_try(
            tmp.path(),
            &["prompts/counter.prompt.md".to_string()],
            &fresh_opts,
            &env
        ),
        0
    );
    let reqs = log.lock().unwrap();
    assert!(
        reqs.iter()
            .any(|(m, p, _)| m == "DELETE" && p == &format!("/v1/try/{PROG_TRY_ID_1}")),
        "standalone --fresh must stop prior program Try {PROG_TRY_ID_1}, got: {reqs:?}"
    );
    let meta_after: Value = serde_json::from_str(&fs::read_to_string(&meta_path).unwrap()).unwrap();
    assert_eq!(meta_after["id"], PROG_TRY_ID_2);
}

#[test]
fn stop_resolves_programs_json_before_story_tries_and_supports_app_map_and_repo_scope() {
    let tmp = tempdir().unwrap();
    let other_repo = tempdir().unwrap();
    let state_dir = tempdir().unwrap();
    init_git_repo(tmp.path());
    write_repo(tmp.path());
    commit_all(tmp.path());

    let real_root = fs::canonicalize(tmp.path()).unwrap();
    let other_root = fs::canonicalize(other_repo.path()).unwrap();
    let (origin, log) = spawn_mock_http(10, |_m, _p, _b, _o| {
        (200, json!({"stopped": true}).to_string())
    });

    let mut env = BTreeMap::new();
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state_dir.path().to_string_lossy().into_owned(),
    );
    env.insert("PDD_RUNTIME_URL".to_string(), origin.clone());
    env.insert("GH_TOKEN".to_string(), "ghp_mocktoken123456".to_string());

    let programs_dir = state_dir.path().join("programs");
    fs::create_dir_all(&programs_dir).unwrap();

    // Seed a cross-repo program record that must NEVER match this repo!
    let foreign_hash = sha256_hex(
        format!(
            "{}\0prompts/counter.prompt.md",
            other_root.to_string_lossy()
        )
        .as_bytes(),
    );
    fs::write(
        programs_dir.join(format!("{foreign_hash}.json")),
        serde_json::to_string_pretty(&json!({
            "id": "99999999-9999-4999-8999-999999999999",
            "entry": "prompts/counter.prompt.md",
            "app_map": "app-map.json"
        }))
        .unwrap(),
    )
    .unwrap();

    let prog_file = program_meta_path(state_dir.path(), &real_root, "prompts/counter.prompt.md");
    let seed = || {
        let mut rs = load_repo_state(state_dir.path(), &real_root);
        rs.tries.insert(
            "tests/counter.json".to_string(),
            json!({
                "id": STORY_TRY_ID,
                "story": "counter",
                "prompt_hashes": { "prompts/counter.prompt.md": "abc" },
                "simulation_scope": { "appMap": "app-map.json" }
            }),
        );
        save_repo_state(state_dir.path(), &real_root, &rs).unwrap();
        fs::write(
            &prog_file,
            serde_json::to_string_pretty(&json!({
                "id": PROG_TRY_ID_1,
                "root": real_root.to_string_lossy(),
                "entry": "prompts/counter.prompt.md",
                "app_map": "app-map.json",
                "origin": origin
            }))
            .unwrap(),
        )
        .unwrap();
    };

    let stop_opts = TryOptions {
        stop: true,
        ..TryOptions::default()
    };

    // 1. Repo-scoped scan ignores cross-repo record and finds only this repo's program record.
    seed();
    let found = find_open_program_tries_for_target(
        state_dir.path(),
        tmp.path(),
        &real_root,
        tmp.path(),
        "prompts/counter.prompt.md",
    );
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].1, PROG_TRY_ID_1);

    // 2. `--stop prompts/counter.prompt.md` stops standalone program Try ahead of Story Try.
    assert_eq!(
        run_try(
            tmp.path(),
            &["prompts/counter.prompt.md".to_string()],
            &stop_opts,
            &env
        ),
        0
    );
    assert!(!prog_file.exists(), "programs/<hash>.json must be deleted");
    let rs_after = load_repo_state(state_dir.path(), &real_root);
    assert_eq!(
        rs_after.tries["tests/counter.json"]["id"], STORY_TRY_ID,
        "Story Try must remain untouched"
    );

    // 3. `--stop app-map.json` resolves standalone program Try by `app_map` field.
    seed();
    assert_eq!(
        run_try(tmp.path(), &["app-map.json".to_string()], &stop_opts, &env),
        0
    );
    assert!(!prog_file.exists());

    // 4. With no standalone program Try open, `--stop app-map.json` falls back to Story Try (`simulation_scope.appMap`).
    assert_eq!(
        run_try(tmp.path(), &["app-map.json".to_string()], &stop_opts, &env),
        0
    );
    let rs_final = load_repo_state(state_dir.path(), &real_root);
    assert!(rs_final.tries.is_empty());

    let reqs = log.lock().unwrap();
    let deletes: Vec<&str> = reqs
        .iter()
        .filter(|(m, _, _)| m == "DELETE")
        .map(|(_, p, _)| p.as_str())
        .collect();
    assert_eq!(
        deletes,
        vec![
            format!("/v1/try/{PROG_TRY_ID_1}"),
            format!("/v1/try/{PROG_TRY_ID_1}"),
            format!("/v1/try/{STORY_TRY_ID}"),
        ]
    );
}
