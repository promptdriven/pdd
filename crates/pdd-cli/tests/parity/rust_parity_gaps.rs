//! Red->Green regression tests for Rust CLI parity gaps:
//! 1. `pdd lint --ai --ai-emit-verify` and `--ai-apply` hidden host-plumbing round-trip & safety guards
//! 2. `pdd <prompt.prompt.md> --page` browser launch (respecting `--no-open`, `PDD_NO_BROWSER=1`, headless Linux)
//! 3. Custom `~/.config/pdd/agents.json` providers in `pdd lint --ai --provider <custom>`
//! 4. Same-origin `valid_browser_link()` validation before printing/opening server-returned Try & Report URLs

use super::mock_lint;

use serde_json::{json, Value};
use std::fs;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::process::Command;
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Arc,
};
use std::thread;
use tempfile::tempdir;

fn git(dir: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(dir)
        .output()
        .expect("git");
    assert!(
        out.status.success(),
        "git {args:?} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn init_git_repo(dir: &Path) {
    git(dir, &["init", "-q", "-b", "main"]);
    git(dir, &["config", "user.name", "Test"]);
    git(dir, &["config", "user.email", "test@example.com"]);
}

fn commit_all(dir: &Path) {
    git(dir, &["add", "-A"]);
    git(dir, &["commit", "-qm", "init"]);
}

#[cfg(unix)]
fn write_exec_script(path: &Path, body: &str) {
    use std::os::unix::fs::PermissionsExt;
    fs::write(path, body).unwrap();
    let mut perms = fs::metadata(path).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(path, perms).unwrap();
}

struct MockReq {
    method: String,
    path: String,
    body: Vec<u8>,
}

fn spawn_mock_server<F>(max_reqs: usize, handler: F) -> (String, thread::JoinHandle<()>)
where
    F: Fn(&MockReq, &str) -> (u16, String) + Send + Sync + 'static,
{
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let origin = format!("http://127.0.0.1:{port}");
    let origin_for_thread = origin.clone();
    let handler = Arc::new(handler);
    let count = Arc::new(AtomicUsize::new(0));
    let handle = thread::spawn(move || {
        listener.set_nonblocking(false).ok();
        while count.load(Ordering::SeqCst) < max_reqs {
            let Ok((mut stream, _)) = listener.accept() else {
                break;
            };
            count.fetch_add(1, Ordering::SeqCst);
            let _ = stream.set_read_timeout(Some(std::time::Duration::from_secs(5)));
            let mut buf = Vec::new();
            let mut tmp = [0u8; 4096];
            let mut header_end = None;
            let mut content_len = 0usize;
            loop {
                match stream.read(&mut tmp) {
                    Ok(0) => break,
                    Ok(n) => {
                        buf.extend_from_slice(&tmp[..n]);
                        if header_end.is_none() {
                            if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
                                header_end = Some(pos + 4);
                                let hdr_str = String::from_utf8_lossy(&buf[..pos]);
                                for line in hdr_str.lines() {
                                    if let Some((k, v)) = line.split_once(':') {
                                        if k.eq_ignore_ascii_case("content-length") {
                                            content_len = v.trim().parse().unwrap_or(0);
                                        }
                                    }
                                }
                            }
                        }
                        if let Some(he) = header_end {
                            if buf.len() >= he + content_len {
                                break;
                            }
                        }
                    }
                    Err(_) => break,
                }
            }
            let raw = String::from_utf8_lossy(&buf);
            let first_line = raw.lines().next().unwrap_or("");
            let mut parts = first_line.split_whitespace();
            let method = parts.next().unwrap_or("GET").to_string();
            let path = parts.next().unwrap_or("/").to_string();
            let body = header_end.map(|he| buf[he..].to_vec()).unwrap_or_default();
            let req = MockReq { method, path, body };
            let (status, body) = handler(&req, &origin_for_thread);
            let reason = match status {
                200 => "OK",
                404 => "Not Found",
                _ => "Error",
            };
            let resp = format!(
                "HTTP/1.1 {status} {reason}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            let _ = stream.write_all(resp.as_bytes());
            let _ = stream.flush();
        }
    });
    (origin, handle)
}

#[test]
fn bug1_ai_lint_emit_verify_and_apply_plumbing_roundtrip_and_safety_guards() {
    let pdd = env!("CARGO_BIN_EXE_pdd");
    let repo = tempdir().unwrap();
    let scratch = tempdir().unwrap();
    let home = tempdir().unwrap();
    let cache = tempdir().unwrap();

    fs::create_dir_all(repo.path().join("prompts")).unwrap();
    fs::create_dir_all(repo.path().join("src")).unwrap();
    fs::write(
        repo.path().join("prompts/app.prompt.md"),
        "# App\n\nOwn `src/app.mjs`.\nReturn 400 on blank input.\nReject negative counts.\n\n## Dependencies\n\nNone.\n",
    )
    .unwrap();
    fs::write(
        repo.path().join("src/app.mjs"),
        "// Prompt: prompts/app.prompt.md\n\nexport const app = () => 400;\n",
    )
    .unwrap();
    init_git_repo(repo.path());
    commit_all(repo.path());

    let run = |args: &[&str]| {
        Command::new(pdd)
            .args(args)
            .current_dir(repo.path())
            .env("HOME", home.path())
            .env("PDD_CACHE_DIR", cache.path())
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env("PATH", "/usr/bin:/bin")
            .output()
            .unwrap()
    };

    // 1. --ai-emit-pack
    let pack_out = run(&["lint", "--ai", "--ai-emit-pack", "prompts/app.prompt.md"]);
    assert_eq!(
        pack_out.status.code(),
        Some(0),
        "emit-pack stderr={}",
        String::from_utf8_lossy(&pack_out.stderr)
    );
    let pack: Value = serde_json::from_slice(&pack_out.stdout).unwrap();
    assert_eq!(pack["schema_version"], "pdd.ai-lint-pack.v1");
    assert_eq!(pack["cache_hit"], false);
    let pack_cache_key = pack["cache_key"].as_str().unwrap().to_string();

    // 2. --ai-emit-verify with 2 real quotes + 1 fabricated quote
    let pass1_file = scratch.path().join("pass1.json");
    fs::write(
        &pass1_file,
        serde_json::to_string_pretty(&json!({
            "findings": [
                {
                    "checklist": "contract",
                    "severity": "high",
                    "file": "prompts/app.prompt.md",
                    "line": 4,
                    "quote": "Return 400 on blank input.",
                    "message": "Does not define non-string input handling.",
                    "suggestion": "State behavior for null and non-string input."
                },
                {
                    "checklist": "contract",
                    "severity": "low",
                    "file": "prompts/app.prompt.md",
                    "line": 5,
                    "quote": "Reject negative counts.",
                    "message": "Nitpick wording.",
                    "suggestion": "Reword."
                },
                {
                    "checklist": "contract",
                    "severity": "high",
                    "file": "prompts/app.prompt.md",
                    "line": 4,
                    "quote": "FABRICATED QUOTE NOT ON DISK",
                    "message": "Hallucinated.",
                    "suggestion": "Drop."
                }
            ]
        }))
        .unwrap(),
    )
    .unwrap();

    let verify_out = run(&[
        "lint",
        "--ai",
        "--ai-emit-verify",
        pass1_file.to_str().unwrap(),
        "prompts/app.prompt.md",
    ]);
    assert_eq!(
        verify_out.status.code(),
        Some(0),
        "emit-verify stderr={}",
        String::from_utf8_lossy(&verify_out.stderr)
    );
    let verify_pack: Value = serde_json::from_slice(&verify_out.stdout).unwrap_or_else(|e| {
        panic!(
            "expected valid verify-pack JSON, err={e}, stdout={}, stderr={}",
            String::from_utf8_lossy(&verify_out.stdout),
            String::from_utf8_lossy(&verify_out.stderr)
        )
    });
    assert_eq!(verify_pack["schema_version"], "pdd.ai-lint-verify-pack.v1");
    assert_eq!(verify_pack["cache_key"], pack_cache_key);
    assert_eq!(verify_pack["needs_verify"], true);
    assert_eq!(verify_pack["funnel"]["raw_candidates"], 3);
    assert_eq!(verify_pack["funnel"]["quote_verified"], 2);
    assert_eq!(verify_pack["funnel"]["quote_dropped"], 1);
    assert_eq!(verify_pack["candidates"].as_array().unwrap().len(), 2);
    assert!(
        !verify_pack["verify_prompt"]
            .as_str()
            .unwrap_or("")
            .is_empty(),
        "verify_prompt should be populated when needs_verify is true"
    );

    // 3. Adaptive gate: single high non-design finding -> needs_verify: false
    let single_high_file = scratch.path().join("single-high.json");
    fs::write(
        &single_high_file,
        serde_json::to_string_pretty(&json!({
            "findings": [{
                "checklist": "contract",
                "severity": "high",
                "file": "prompts/app.prompt.md",
                "line": 4,
                "quote": "Return 400 on blank input.",
                "message": "Missing null input rule.",
                "suggestion": "Add null rule."
            }]
        }))
        .unwrap(),
    )
    .unwrap();
    let sh_out = run(&[
        "lint",
        "--ai",
        "--ai-emit-verify",
        single_high_file.to_str().unwrap(),
        "prompts/app.prompt.md",
    ]);
    assert_eq!(sh_out.status.code(), Some(0));
    let sh_pack: Value = serde_json::from_slice(&sh_out.stdout).unwrap();
    assert_eq!(sh_pack["needs_verify"], false);
    assert_eq!(sh_pack["verify_prompt"], "");

    // 4. --ai-apply safety guard: stale verify_pack.cache_key -> exit 2
    let stale_file = scratch.path().join("stale.json");
    fs::write(
        &stale_file,
        serde_json::to_string_pretty(&json!({
            "verify_pack": {
                "schema_version": "pdd.ai-lint-verify-pack.v1",
                "cache_key": "0".repeat(64),
                "candidates": verify_pack["candidates"],
                "funnel": verify_pack["funnel"]
            },
            "verifier": {
                "decisions": [
                    { "id": "C1", "verdict": "keep" },
                    { "id": "C2", "verdict": "drop" }
                ]
            }
        }))
        .unwrap(),
    )
    .unwrap();
    let stale_out = run(&[
        "lint",
        "--ai",
        "--ai-apply",
        stale_file.to_str().unwrap(),
        "--json",
        "prompts/app.prompt.md",
    ]);
    assert_eq!(stale_out.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&stale_out.stderr).contains("Stale verify_pack"),
        "stderr={}",
        String::from_utf8_lossy(&stale_out.stderr)
    );

    // 5. --ai-apply safety guard: malformed verifier -> exit 0, ai_status: "incomplete", NO cache write
    let malformed_file = scratch.path().join("malformed.json");
    fs::write(
        &malformed_file,
        serde_json::to_string_pretty(&json!({
            "candidates": verify_pack["candidates"],
            "verifier": { "decisions": [{ "id": "C1", "verdict": "maybe" }] }
        }))
        .unwrap(),
    )
    .unwrap();
    let mal_out = run(&[
        "lint",
        "--ai",
        "--ai-apply",
        malformed_file.to_str().unwrap(),
        "--json",
        "prompts/app.prompt.md",
    ]);
    assert_eq!(mal_out.status.code(), Some(0));
    let mal_json: Value = serde_json::from_slice(&mal_out.stdout).unwrap();
    assert_eq!(mal_json["ai_status"], "incomplete");
    assert!(
        mal_json["ai_warning"]
            .as_str()
            .unwrap_or("")
            .contains("malformed verifier"),
        "mal_json={mal_json}"
    );
    assert!(
        !cache
            .path()
            .join("lint")
            .join(format!("{pack_cache_key}.json"))
            .exists(),
        "malformed verifier must NOT write cache"
    );

    // 6. --ai-apply safety guard: unverified Pass-1 when verifier is required -> NO cache write
    let unverified_file = scratch.path().join("unverified.json");
    fs::write(
        &unverified_file,
        serde_json::to_string_pretty(&json!({ "findings": verify_pack["candidates"] })).unwrap(),
    )
    .unwrap();
    let unv_out = run(&[
        "lint",
        "--ai",
        "--ai-apply",
        unverified_file.to_str().unwrap(),
        "--json",
        "prompts/app.prompt.md",
    ]);
    assert_eq!(unv_out.status.code(), Some(0));
    let unv_json: Value = serde_json::from_slice(&unv_out.stdout).unwrap();
    assert_eq!(unv_json["ai_status"], "ok");
    assert_eq!(unv_json["funnel"]["verifier_ran"], false);
    assert!(
        !cache
            .path()
            .join("lint")
            .join(format!("{pack_cache_key}.json"))
            .exists(),
        "unverified Pass-1 must NOT poison cache"
    );

    // 7. --ai-apply preserves candidate IDs when C1 disappears on disk (C2 does NOT shift to C1)
    let shift_file = scratch.path().join("shift.json");
    fs::write(
        &shift_file,
        serde_json::to_string_pretty(&json!({
            "candidates": [
                {
                    "id": "C1",
                    "checklist": "contract",
                    "severity": "high",
                    "file": "prompts/app.prompt.md",
                    "line": 4,
                    "quote": "GONE FROM DISK",
                    "message": "Gone.",
                    "suggestion": "None."
                },
                {
                    "id": "C2",
                    "checklist": "contract",
                    "severity": "high",
                    "file": "prompts/app.prompt.md",
                    "line": 5,
                    "quote": "Reject negative counts.",
                    "message": "Real C2.",
                    "suggestion": "Clarify zero vs negative."
                }
            ],
            "verifier": {
                "decisions": [
                    { "id": "C1", "verdict": "drop", "reason": "Gone." },
                    { "id": "C2", "verdict": "keep", "reason": "Real." }
                ]
            }
        }))
        .unwrap(),
    )
    .unwrap();
    let shift_out = run(&[
        "lint",
        "--ai",
        "--ai-apply",
        shift_file.to_str().unwrap(),
        "--json",
        "prompts/app.prompt.md",
    ]);
    assert_eq!(shift_out.status.code(), Some(0));
    let shift_json: Value = serde_json::from_slice(&shift_out.stdout).unwrap();
    assert_eq!(shift_json["findings"].as_array().unwrap().len(), 1);
    assert_eq!(shift_json["findings"][0]["message"], "Real C2.");

    // Clear cache so we test full roundtrip cache write cleanly.
    let _ = fs::remove_dir_all(cache.path().join("lint"));

    // 8. Full valid --ai-apply with verify_pack + decisions -> writes cache & outputs exact funnel
    let apply_file = scratch.path().join("apply.json");
    fs::write(
        &apply_file,
        serde_json::to_string_pretty(&json!({
            "verify_pack": verify_pack,
            "verifier": {
                "decisions": [
                    { "id": "C1", "verdict": "keep", "reason": "Missing null input contract." },
                    { "id": "C2", "verdict": "drop", "reason": "Stylistic nitpick." }
                ]
            }
        }))
        .unwrap(),
    )
    .unwrap();
    let apply_out = run(&[
        "lint",
        "--ai",
        "--ai-apply",
        apply_file.to_str().unwrap(),
        "--json",
        "prompts/app.prompt.md",
    ]);
    assert_eq!(
        apply_out.status.code(),
        Some(0),
        "apply stderr={}",
        String::from_utf8_lossy(&apply_out.stderr)
    );
    let applied: Value = serde_json::from_slice(&apply_out.stdout).unwrap();
    assert_eq!(applied["schema_version"], "pdd.ai-lint.v2");
    assert_eq!(applied["ai_status"], "ok");
    assert_eq!(
        applied["funnel"],
        json!({
            "raw_candidates": 3,
            "quote_verified": 2,
            "quote_dropped": 1,
            "verifier_ran": true,
            "verifier_kept": 1,
            "verifier_dropped": 1,
            "cap7_dropped": 0,
            "final_count": 1
        })
    );
    assert_eq!(applied["findings"].as_array().unwrap().len(), 1);
    assert_eq!(
        applied["findings"][0]["message"],
        "Does not define non-string input handling."
    );

    // 9. Subsequent --ai-emit-pack now sees cache_hit: true!
    let pack2_out = run(&["lint", "--ai", "--ai-emit-pack", "prompts/app.prompt.md"]);
    assert_eq!(pack2_out.status.code(), Some(0));
    let pack2: Value = serde_json::from_slice(&pack2_out.stdout).unwrap();
    assert_eq!(pack2["cache_hit"], true);

    // 10. Plain-text `--ai-apply` output (without `--json`) renders verified finding cleanly
    let text_apply_out = run(&[
        "lint",
        "--ai",
        "--ai-apply",
        apply_file.to_str().unwrap(),
        "prompts/app.prompt.md",
    ]);
    assert_eq!(text_apply_out.status.code(), Some(0));
    let text_stdout = String::from_utf8_lossy(&text_apply_out.stdout);
    assert!(
        text_stdout.contains("Does not define non-string input handling."),
        "plain-text --ai-apply stdout={text_stdout}"
    );

    // 11. `--ai-emit-verify -` reads Pass-1 JSON from stdin
    let mut stdin_child = Command::new(pdd)
        .args([
            "lint",
            "--ai",
            "--ai-emit-verify",
            "-",
            "prompts/app.prompt.md",
        ])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_CACHE_DIR", cache.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", "/usr/bin:/bin")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    {
        let mut sin = stdin_child.stdin.take().unwrap();
        sin.write_all(&fs::read(&pass1_file).unwrap()).unwrap();
    }
    let stdin_out = stdin_child.wait_with_output().unwrap();
    assert_eq!(
        stdin_out.status.code(),
        Some(0),
        "stdin verify stderr={}",
        String::from_utf8_lossy(&stdin_out.stderr)
    );
    let stdin_pack: Value = serde_json::from_slice(&stdin_out.stdout).unwrap();
    assert_eq!(stdin_pack["schema_version"], "pdd.ai-lint-verify-pack.v1");
    assert_eq!(stdin_pack["funnel"]["quote_verified"], 2);

    // 12. Unreadable JSON payload to `--ai-apply` -> advisory exit 0 with ai_status: "incomplete"
    let garbage_file = scratch.path().join("garbage.txt");
    fs::write(&garbage_file, "not valid json at all").unwrap();
    let garbage_out = run(&[
        "lint",
        "--ai",
        "--ai-apply",
        garbage_file.to_str().unwrap(),
        "--json",
        "prompts/app.prompt.md",
    ]);
    assert_eq!(garbage_out.status.code(), Some(0));
    let garbage_json: Value = serde_json::from_slice(&garbage_out.stdout).unwrap();
    assert_eq!(garbage_json["ai_status"], "incomplete");
    assert!(garbage_json["ai_warning"]
        .as_str()
        .unwrap_or("")
        .contains("unreadable JSON payload"));

    // 13. Non-JSON input to `--ai-emit-verify` -> exit 2
    let bad_verify_out = run(&[
        "lint",
        "--ai",
        "--ai-emit-verify",
        garbage_file.to_str().unwrap(),
        "prompts/app.prompt.md",
    ]);
    assert_eq!(bad_verify_out.status.code(), Some(2));

    // 14. Symlink rejected for plumbing input -> exit 2
    #[cfg(unix)]
    {
        let link_path = scratch.path().join("pass1-link.json");
        std::os::unix::fs::symlink(&pass1_file, &link_path).unwrap();
        let sym_out = run(&[
            "lint",
            "--ai",
            "--ai-emit-verify",
            link_path.to_str().unwrap(),
            "prompts/app.prompt.md",
        ]);
        assert_eq!(sym_out.status.code(), Some(2));
    }
}

#[cfg(unix)]
#[test]
fn bug3_custom_agents_json_provider_accepted_and_executed() {
    let pdd = env!("CARGO_BIN_EXE_pdd");
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let bin_dir = tempdir().unwrap();
    let cache = tempdir().unwrap();
    let marker_file = bin_dir.path().join("invoked.txt");

    fs::create_dir_all(repo.path().join("prompts")).unwrap();
    fs::write(
        repo.path().join("prompts/app.prompt.md"),
        "# App\n\nReturn 400 on blank input.\n\n## Dependencies\n\nNone.\n",
    )
    .unwrap();
    init_git_repo(repo.path());
    commit_all(repo.path());

    // Create a fake custom codex binary that verifies custom env + writes JSON to --output-last-message
    let custom_bin = bin_dir.path().join("my-custom-codex-bin");
    write_exec_script(
        &custom_bin,
        &format!(
            r#"#!/bin/sh
out=""
while [ "$#" -gt 0 ]; do
  if [ "$1" = "--output-last-message" ]; then
    out="$2"
    shift 2
    continue
  fi
  shift
done
printf '%s\n' "${{CUSTOM_AGENT_TOKEN_TAG:-missing}}" > "{marker}"
payload='{{"findings":[{{"checklist":"contract","severity":"high","file":"prompts/app.prompt.md","line":3,"quote":"Return 400 on blank input.","message":"Missing non-string handling.","suggestion":"Document null and non-string inputs."}}]}}'
if [ -n "$out" ]; then
  printf '%s\n' "$payload" > "$out"
else
  printf '%s\n' "$payload"
fi
"#,
            marker = marker_file.display()
        ),
    );

    let cfg_dir = home.path().join(".config/pdd");
    fs::create_dir_all(&cfg_dir).unwrap();
    fs::write(
        cfg_dir.join("agents.json"),
        serde_json::to_string_pretty(&json!({
            "agents": [
                {
                    "name": "MyCustomCodex",
                    "kind": "codex",
                    "command": custom_bin.to_string_lossy(),
                    "env": {
                        "CUSTOM_AGENT_TOKEN_TAG": "from-agents-json"
                    }
                },
                {
                    "name": "MissingCustom",
                    "kind": "claude",
                    "command": "/nonexistent/path/to/custom-claude"
                },
                {
                    "name": "AgyCustom",
                    "kind": "agy",
                    "command": custom_bin.to_string_lossy()
                }
            ]
        }))
        .unwrap(),
    )
    .unwrap();

    // 1. Custom provider from ~/.config/pdd/agents.json is accepted, executed with its env, and returns findings
    let out = Command::new(pdd)
        .args([
            "lint",
            "--ai",
            "--provider",
            "MyCustomCodex",
            "--json",
            "prompts/app.prompt.md",
        ])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_CACHE_DIR", cache.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", "/usr/bin:/bin")
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "custom provider should succeed, stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(parsed["provider"], "MyCustomCodex");
    assert_eq!(parsed["ai_status"], "ok");
    assert_eq!(parsed["findings"].as_array().unwrap().len(), 1);
    assert_eq!(
        fs::read_to_string(&marker_file).unwrap().trim(),
        "from-agents-json"
    );

    // 2. Case-insensitive match via --agent alias works too
    let ci_out = Command::new(pdd)
        .args([
            "lint",
            "--ai",
            "--agent",
            "mycustomcodex",
            "--json",
            "prompts/app.prompt.md",
        ])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_CACHE_DIR", cache.path())
        .env("PDD_AI_LINT_NO_CACHE", "1")
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", "/usr/bin:/bin")
        .output()
        .unwrap();
    assert_eq!(ci_out.status.code(), Some(0));
    let ci_json: Value = serde_json::from_slice(&ci_out.stdout).unwrap();
    assert_eq!(ci_json["provider"], "MyCustomCodex");
    assert_eq!(ci_json["ai_status"], "ok");

    // 3. Custom agent with missing command exits 0 (advisory unavailable), NOT exit 2
    let miss_out = Command::new(pdd)
        .args([
            "lint",
            "--ai",
            "--provider",
            "MissingCustom",
            "--json",
            "prompts/app.prompt.md",
        ])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_CACHE_DIR", cache.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", "/usr/bin:/bin")
        .output()
        .unwrap();
    assert_eq!(
        miss_out.status.code(),
        Some(0),
        "missing custom command must be advisory exit 0, stderr={}",
        String::from_utf8_lossy(&miss_out.stderr)
    );
    let miss_json: Value = serde_json::from_slice(&miss_out.stdout).unwrap();
    assert_eq!(miss_json["ai_status"], "unavailable");
    assert_eq!(miss_json["provider"], "MissingCustom");

    // 4. Custom agent with unsupported kind (agy) exits 0 (advisory unavailable), NOT exit 2
    let agy_custom_out = Command::new(pdd)
        .args([
            "lint",
            "--ai",
            "--provider",
            "AgyCustom",
            "--json",
            "prompts/app.prompt.md",
        ])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_CACHE_DIR", cache.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", "/usr/bin:/bin")
        .output()
        .unwrap();
    assert_eq!(agy_custom_out.status.code(), Some(0));
    let agy_custom_json: Value = serde_json::from_slice(&agy_custom_out.stdout).unwrap();
    assert_eq!(agy_custom_json["ai_status"], "unavailable");

    // 5. Unknown provider STILL exits 2 with helpful message mentioning agents.json
    let unknown_out = Command::new(pdd)
        .args([
            "lint",
            "--ai",
            "--provider",
            "totally-unknown-provider",
            "prompts/app.prompt.md",
        ])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_CACHE_DIR", cache.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", "/usr/bin:/bin")
        .output()
        .unwrap();
    assert_eq!(unknown_out.status.code(), Some(2));
    let unknown_err = String::from_utf8_lossy(&unknown_out.stderr);
    assert!(unknown_err.contains("Unsupported --provider"));
    assert!(unknown_err.contains("agents.json"));
}

#[cfg(unix)]
#[test]
fn bug2_prompt_page_opens_browser_and_respects_guards() {
    let pdd = env!("CARGO_BIN_EXE_pdd");
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let state = tempdir().unwrap();
    let fake_bin = tempdir().unwrap();

    fs::create_dir_all(repo.path().join("prompts")).unwrap();
    fs::write(
        repo.path().join("prompts/screen.prompt.md"),
        "# Counter Screen\n\nRender `<main><h1>Counter</h1></main>` HTML screen.\n\n## Dependencies\n\nNone.\n",
    )
    .unwrap();
    init_git_repo(repo.path());
    commit_all(repo.path());

    // Fake `open` (macOS) and `xdg-open` (Linux) that log opened URLs to a file
    let open_log = fake_bin.path().join("opened-urls.log");
    let launcher_script = format!(
        "#!/bin/sh\nprintf '%s\\n' \"$1\" >> \"{}\"\n",
        open_log.display()
    );
    write_exec_script(&fake_bin.path().join("open"), &launcher_script);
    write_exec_script(&fake_bin.path().join("xdg-open"), &launcher_script);

    // Mock `gh` returning a dummy token
    write_exec_script(
        &fake_bin.path().join("gh"),
        "#!/bin/sh\nif [ \"$1\" = \"auth\" ] && [ \"$2\" = \"token\" ]; then echo 'ghp_mocktoken123456'; exit 0; fi\nif [ \"$1\" = \"api\" ]; then echo 'mockuser 4242'; exit 0; fi\nexit 0\n",
    );

    // Valid same-origin Try URL -> opens browser by default, skips with --no-open, PDD_NO_BROWSER=1, and headless Linux
    let (origin, _srv) = spawn_mock_server(64, |req, origin| {
        if req.method == "GET" && req.path == "/v1/capacity" {
            return (200, json!({ "ok": true }).to_string());
        }
        if req.method == "POST" && req.path == "/v1/lint" {
            let rid = serde_json::from_slice::<Value>(&req.body)
                .ok()
                .and_then(|v| v.get("requestId").and_then(Value::as_str).map(String::from))
                .or_else(|| {
                    let s = String::from_utf8_lossy(&req.body);
                    let pos = s.find("\"requestId\":\"")?;
                    let rest = &s[pos + 13..];
                    Some(rest[..rest.find('"')?].to_string())
                })
                .unwrap_or_else(|| "11111111-1111-4111-8111-111111111110".to_string());
            return (
                200,
                mock_lint::passing_lint_job_from_body(&rid, &req.body).to_string(),
            );
        }
        if req.method == "POST" && req.path == "/v1/try" {
            let rid = {
                let s = String::from_utf8_lossy(&req.body);
                s.find("\"requestId\":\"")
                    .and_then(|pos| {
                        let rest = &s[pos + 13..];
                        Some(rest[..rest.find('"')?].to_string())
                    })
                    .unwrap_or_else(|| "11111111-1111-4111-8111-111111111111".to_string())
            };
            return (
                200,
                json!({
                    "id": rid,
                    "requestId": rid,
                    "command": "try",
                    "state": "passed",
                    "result": {
                        "id": rid,
                        "url": format!("{origin}/s/tok_page_123/"),
                        "session": { "id": rid, "state": "running" }
                    }
                })
                .to_string(),
            );
        }
        if req.method == "GET" && req.path.starts_with("/v1/try/") && req.path.contains("/world") {
            return (
                200,
                json!({
                    "version": "0123456789abcdef0123456789abcdef:1",
                    "world": {}
                })
                .to_string(),
            );
        }
        if req.method == "GET" && req.path.starts_with("/v1/runs/") {
            let rid = req
                .path
                .trim_start_matches("/v1/runs/")
                .split('?')
                .next()
                .unwrap_or("");
            return (
                200,
                json!({
                    "id": rid,
                    "requestId": rid,
                    "command": "try",
                    "state": "passed",
                    "result": {
                        "id": rid,
                        "url": format!("{origin}/s/tok_page_123/"),
                        "session": { "id": rid, "state": "running" }
                    }
                })
                .to_string(),
            );
        }
        (200, json!({ "ok": true }).to_string())
    });

    let sys_path = std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".into());
    let full_path = format!("{}:{sys_path}", fake_bin.path().display());

    // 1a. `pdd prompts/screen.prompt.md --page` opens the browser!
    let out_open = Command::new(pdd)
        .args(["prompts/screen.prompt.md", "--page"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_RUNTIME_URL", &origin)
        .env_remove("GH_TOKEN")
        .env_remove("PDD_RUNTIME_TOKEN")
        .envs(mock_lint::HOSTED_TEST_ENV)
        .env("DISPLAY", ":0")
        .env_remove("PDD_NO_BROWSER")
        .env("PATH", &full_path)
        .output()
        .unwrap();
    assert_eq!(
        out_open.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&out_open.stderr)
    );
    let expected_url = format!("{origin}/s/tok_page_123/");
    assert!(
        String::from_utf8_lossy(&out_open.stdout).contains(&expected_url),
        "stdout={}",
        String::from_utf8_lossy(&out_open.stdout)
    );
    let opened = fs::read_to_string(&open_log).unwrap_or_default();
    assert_eq!(
        opened.lines().collect::<Vec<_>>(),
        vec![expected_url.as_str()],
        "pdd <prompt.prompt.md> --page must invoke browser opener with validated Try URL"
    );

    // 1b. `--no-open` suppresses browser launch
    let _ = fs::remove_file(&open_log);
    let out_no_open = Command::new(pdd)
        .args(["prompts/screen.prompt.md", "--page", "--no-open"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_RUNTIME_URL", &origin)
        .env_remove("GH_TOKEN")
        .env_remove("PDD_RUNTIME_TOKEN")
        .envs(mock_lint::HOSTED_TEST_ENV)
        .env("DISPLAY", ":0")
        .env_remove("PDD_NO_BROWSER")
        .env("PATH", &full_path)
        .output()
        .unwrap();
    assert_eq!(out_no_open.status.code(), Some(0));
    assert!(
        !open_log.exists(),
        "--no-open must NOT invoke browser launcher"
    );

    // 1c. `PDD_NO_BROWSER=1` suppresses browser launch
    let out_env_no_browser = Command::new(pdd)
        .args(["prompts/screen.prompt.md", "--page"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_RUNTIME_URL", &origin)
        .env_remove("GH_TOKEN")
        .env_remove("PDD_RUNTIME_TOKEN")
        .envs(mock_lint::HOSTED_TEST_ENV)
        .env("DISPLAY", ":0")
        .env("PDD_NO_BROWSER", "1")
        .env("PATH", &full_path)
        .output()
        .unwrap();
    assert_eq!(out_env_no_browser.status.code(), Some(0));
    assert!(
        !open_log.exists(),
        "PDD_NO_BROWSER=1 must NOT invoke browser launcher"
    );

    // 1d. Headless Linux (no DISPLAY / WAYLAND_DISPLAY) suppresses browser launch
    #[cfg(all(not(target_os = "macos"), not(target_os = "windows")))]
    {
        let out_headless = Command::new(pdd)
            .args(["prompts/screen.prompt.md", "--page"])
            .current_dir(repo.path())
            .env("HOME", home.path())
            .env("PDD_STATE_DIR", state.path())
            .env("PDD_RUNTIME_URL", &origin)
            .env_remove("GH_TOKEN")
            .env_remove("PDD_RUNTIME_TOKEN")
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env_remove("DISPLAY")
            .env_remove("WAYLAND_DISPLAY")
            .env_remove("PDD_NO_BROWSER")
            .env("PATH", &full_path)
            .output()
            .unwrap();
        assert_eq!(out_headless.status.code(), Some(0));
        assert!(
            !open_log.exists(),
            "headless Linux without DISPLAY/WAYLAND_DISPLAY must NOT invoke browser launcher"
        );
    }
}

#[cfg(unix)]
#[test]
fn bug4_browser_link_validation_rejects_untrusted_try_and_report_urls() {
    let pdd = env!("CARGO_BIN_EXE_pdd");
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let state = tempdir().unwrap();
    let fake_bin = tempdir().unwrap();

    fs::create_dir_all(repo.path().join("prompts")).unwrap();
    fs::create_dir_all(repo.path().join("user_stories")).unwrap();
    fs::create_dir_all(repo.path().join("tests")).unwrap();
    fs::write(
        repo.path().join("prompts/screen.prompt.md"),
        "# Counter Screen\n\nRender `<main><h1>Counter</h1></main>` HTML screen.\n\n## Dependencies\n\nNone.\n",
    )
    .unwrap();
    fs::write(
        repo.path().join("user_stories/screen.md"),
        "# Counter Screen\n\nAs a user, I want to see the counter screen.\n\n## Acceptance criteria\n\n- AC1: Renders heading.\n",
    )
    .unwrap();
    fs::write(
        repo.path().join("tests/screen.json"),
        serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/screen.md",
            "entry_path": "prompts/screen.prompt.md",
            "steps": [{
                "step_id": "s1",
                "operation": "render",
                "input": {},
                "checks": [["AC1", "result", "/ok", "=", true]]
            }]
        }))
        .unwrap(),
    )
    .unwrap();
    init_git_repo(repo.path());
    commit_all(repo.path());

    let open_log = fake_bin.path().join("opened-urls.log");
    let launcher_script = format!(
        "#!/bin/sh\nprintf '%s\\n' \"$1\" >> \"{}\"\n",
        open_log.display()
    );
    write_exec_script(&fake_bin.path().join("open"), &launcher_script);
    write_exec_script(&fake_bin.path().join("xdg-open"), &launcher_script);
    write_exec_script(
        &fake_bin.path().join("gh"),
        "#!/bin/sh\nif [ \"$1\" = \"auth\" ] && [ \"$2\" = \"token\" ]; then echo 'ghp_mocktoken123456'; exit 0; fi\nif [ \"$1\" = \"api\" ]; then echo 'mockuser 4242'; exit 0; fi\nexit 0\n",
    );
    let sys_path = std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".into());
    let full_path = format!("{}:{sys_path}", fake_bin.path().display());

    // 1. Cross-origin Try URL on standalone `pdd prompts/screen.prompt.md --page` -> refused (exit 3), never printed/opened
    let (evil_origin, _evil_srv) = spawn_mock_server(4, |req, _origin| {
        if req.method == "GET" && req.path == "/v1/capacity" {
            return (200, json!({ "ok": true }).to_string());
        }
        if req.method == "POST" && req.path == "/v1/lint" {
            let rid = serde_json::from_slice::<Value>(&req.body)
                .ok()
                .and_then(|v| v.get("requestId").and_then(Value::as_str).map(String::from))
                .or_else(|| {
                    let s = String::from_utf8_lossy(&req.body);
                    let pos = s.find("\"requestId\":\"")?;
                    let rest = &s[pos + 13..];
                    Some(rest[..rest.find('"')?].to_string())
                })
                .unwrap_or_else(|| "11111111-1111-4111-8111-111111111110".to_string());
            return (
                200,
                mock_lint::passing_lint_job_from_body(&rid, &req.body).to_string(),
            );
        }
        if req.method == "POST" && req.path == "/v1/try" {
            let rid = {
                let s = String::from_utf8_lossy(&req.body);
                s.find("\"requestId\":\"")
                    .and_then(|pos| {
                        let rest = &s[pos + 13..];
                        Some(rest[..rest.find('"')?].to_string())
                    })
                    .unwrap_or_else(|| "22222222-2222-4222-8222-222222222222".to_string())
            };
            return (
                200,
                json!({
                    "id": rid,
                    "requestId": rid,
                    "command": "try",
                    "state": "passed",
                    "result": {
                        "id": rid,
                        "url": "https://evil.example/s/stolen_tok/",
                        "session": { "id": rid, "state": "running" }
                    }
                })
                .to_string(),
            );
        }
        (200, json!({ "ok": true }).to_string())
    });

    let evil_out = Command::new(pdd)
        .args(["prompts/screen.prompt.md", "--page"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_RUNTIME_URL", &evil_origin)
        .env_remove("GH_TOKEN")
        .env_remove("PDD_RUNTIME_TOKEN")
        .envs(mock_lint::HOSTED_TEST_ENV)
        .env("DISPLAY", ":0")
        .env_remove("PDD_NO_BROWSER")
        .env("PATH", &full_path)
        .output()
        .unwrap();
    assert_eq!(
        evil_out.status.code(),
        Some(3),
        "cross-origin Try URL must fail closed with exit 3, stdout={}, stderr={}",
        String::from_utf8_lossy(&evil_out.stdout),
        String::from_utf8_lossy(&evil_out.stderr)
    );
    assert!(
        !String::from_utf8_lossy(&evil_out.stdout).contains("evil.example"),
        "refused cross-origin Try URL must never be printed to stdout"
    );
    assert!(
        !String::from_utf8_lossy(&evil_out.stderr).contains("stolen_tok"),
        "refusal message must not echo the secret Try link token"
    );
    let evil_err = String::from_utf8_lossy(&evil_out.stderr);
    assert!(
        evil_err.contains("Try link refused") || evil_err.contains("is not confirmed running"),
        "stderr={evil_err}"
    );
    assert!(
        !open_log.exists(),
        "refused cross-origin Try URL must NEVER be passed to browser launcher"
    );

    // 2. Non-http(s) Try URL (`javascript:alert(1)`) on Story `pdd screen --no-wait` -> refused (exit 3), never printed/opened
    let (js_origin, _js_srv) = spawn_mock_server(4, |req, _origin| {
        if req.method == "GET" && req.path == "/v1/capacity" {
            return (200, json!({ "ok": true }).to_string());
        }
        if req.method == "POST" && req.path == "/v1/lint" {
            let rid = serde_json::from_slice::<Value>(&req.body)
                .ok()
                .and_then(|v| v.get("requestId").and_then(Value::as_str).map(String::from))
                .or_else(|| {
                    let s = String::from_utf8_lossy(&req.body);
                    let pos = s.find("\"requestId\":\"")?;
                    let rest = &s[pos + 13..];
                    Some(rest[..rest.find('"')?].to_string())
                })
                .unwrap_or_else(|| "11111111-1111-4111-8111-111111111110".to_string());
            return (
                200,
                mock_lint::passing_lint_job_from_body(&rid, &req.body).to_string(),
            );
        }
        if req.method == "POST" && req.path == "/v1/try" {
            let rid = {
                let s = String::from_utf8_lossy(&req.body);
                s.find("\"requestId\":\"")
                    .and_then(|pos| {
                        let rest = &s[pos + 13..];
                        Some(rest[..rest.find('"')?].to_string())
                    })
                    .unwrap_or_else(|| "55555555-5555-4555-8555-555555555555".to_string())
            };
            return (
                200,
                json!({
                    "id": rid,
                    "requestId": rid,
                    "command": "try",
                    "state": "passed",
                    "result": {
                        "id": rid,
                        "url": "javascript:alert(1)",
                        "session": { "id": rid, "state": "running" }
                    }
                })
                .to_string(),
            );
        }
        (200, json!({ "ok": true }).to_string())
    });

    let js_out = Command::new(pdd)
        .args(["screen", "--no-wait"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_RUNTIME_URL", &js_origin)
        .env_remove("GH_TOKEN")
        .env_remove("PDD_RUNTIME_TOKEN")
        .envs(mock_lint::HOSTED_TEST_ENV)
        .env("DISPLAY", ":0")
        .env_remove("PDD_NO_BROWSER")
        .env("PATH", &full_path)
        .output()
        .unwrap();
    assert_eq!(
        js_out.status.code(),
        Some(3),
        "javascript: Try URL must fail closed with exit 3, stdout={}, stderr={}",
        String::from_utf8_lossy(&js_out.stdout),
        String::from_utf8_lossy(&js_out.stderr)
    );
    assert!(!String::from_utf8_lossy(&js_out.stdout).contains("javascript:"));
    let js_err = String::from_utf8_lossy(&js_out.stderr);
    assert!(
        js_err.contains("Try link refused") || js_err.contains("is not confirmed running"),
        "stderr={js_err}"
    );
    assert!(!open_log.exists());

    // 3. Cross-origin `report_url` on `pdd test --request <UUID> --json` is stripped, valid same-origin is preserved
    let bad_req_id = "33333333-3333-4333-8333-333333333333";
    let good_req_id = "44444444-4444-4444-8444-444444444444";
    let (rep_origin, _rep_srv) = spawn_mock_server(4, move |req, origin| {
        if req.path == format!("/v1/runs/{bad_req_id}") {
            return (
                200,
                json!({
                    "id": bad_req_id,
                    "requestId": bad_req_id,
                    "command": "check",
                    "state": "passed",
                    "report_url": "https://evil.example/r/bad-report",
                    "usage": { "calls": 1, "accounting_complete": true }
                })
                .to_string(),
            );
        }
        if req.path == format!("/v1/runs/{good_req_id}") {
            return (
                200,
                json!({
                    "id": good_req_id,
                    "requestId": good_req_id,
                    "command": "check",
                    "state": "passed",
                    "report_url": format!("{origin}/r/rep_ok-1.2"),
                    "usage": { "calls": 1, "accounting_complete": true }
                })
                .to_string(),
            );
        }
        (404, "{}".to_string())
    });

    let bad_rep = Command::new(pdd)
        .args(["test", "--request", bad_req_id, "--json"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_RUNTIME_URL", &rep_origin)
        .env_remove("GH_TOKEN")
        .env_remove("PDD_RUNTIME_TOKEN")
        .envs(mock_lint::HOSTED_TEST_ENV)
        .env("PATH", &full_path)
        .output()
        .unwrap();
    assert_eq!(bad_rep.status.code(), Some(0));
    let bad_rep_json: Value = serde_json::from_slice(&bad_rep.stdout).unwrap();
    assert!(
        bad_rep_json.get("report_url").is_none() || bad_rep_json["report_url"].is_null(),
        "cross-origin report_url must be dropped: {bad_rep_json}"
    );
    assert!(
        bad_rep_json["rows"][0]["report_url"].is_null(),
        "cross-origin row report_url must be dropped: {bad_rep_json}"
    );

    let good_rep = Command::new(pdd)
        .args(["test", "--request", good_req_id, "--json"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_RUNTIME_URL", &rep_origin)
        .env_remove("GH_TOKEN")
        .env_remove("PDD_RUNTIME_TOKEN")
        .envs(mock_lint::HOSTED_TEST_ENV)
        .env("PATH", &full_path)
        .output()
        .unwrap();
    assert_eq!(good_rep.status.code(), Some(0));
    let good_rep_json: Value = serde_json::from_slice(&good_rep.stdout).unwrap();
    assert_eq!(
        good_rep_json["report_url"],
        format!("{rep_origin}/r/rep_ok-1.2")
    );
}

#[cfg(unix)]
struct AiLintCacheFixture {
    root: tempfile::TempDir,
    scratch: tempfile::TempDir,
}

#[cfg(unix)]
impl AiLintCacheFixture {
    fn new() -> Self {
        let root = tempdir().unwrap();
        let scratch = tempdir().unwrap();
        fs::create_dir(root.path().join("prompts")).unwrap();
        fs::write(
            root.path().join("prompts/app.prompt.md"),
            "# App\n\nReturn 400 on blank input.\nReject negative counts.\n",
        )
        .unwrap();
        init_git_repo(root.path());
        commit_all(root.path());
        Self { root, scratch }
    }

    fn run(&self, args: &[&str], verify_min: Option<&str>, cap: Option<&str>) -> Value {
        let mut command = Command::new(env!("CARGO_BIN_EXE_pdd"));
        command
            .args([
                "lint",
                "--ai",
                "--provider",
                "claude",
                "--json",
                "prompts/app.prompt.md",
            ])
            .args(args)
            .current_dir(self.root.path())
            .env_clear()
            .env("HOME", self.scratch.path())
            .env("PDD_CACHE_DIR", self.scratch.path().join("cache"))
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env(
                "PATH",
                format!("{}:/usr/bin:/bin", self.scratch.path().display()),
            );
        if let Some(min) = verify_min {
            command.env("PDD_AI_LINT_VERIFY_MIN", min);
        }
        if let Some(cap) = cap {
            command.env("PDD_AI_LINT_MAX_FINDINGS", cap);
        }
        let output = command.output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        serde_json::from_slice(&output.stdout).unwrap()
    }

    fn findings(&self) -> [Value; 2] {
        [
            json!({
                "checklist": "contract", "severity": "high",
                "file": "prompts/app.prompt.md", "line": 3, "quote": "Return 400 on blank input.",
                "message": "Define non-string inputs.", "suggestion": "Specify the return value."
            }),
            json!({
                "checklist": "contract", "severity": "low",
                "file": "prompts/app.prompt.md", "line": 4, "quote": "Reject negative counts.",
                "message": "Define the error.", "suggestion": "Specify the error code."
            }),
        ]
    }

    fn fake_provider(&self, findings: &[Value]) {
        write_exec_script(
            &self.scratch.path().join("claude"),
            &format!(
                "#!/bin/sh\nif grep -q 'VERIFIER DECISION RULES'; then\n  echo '{{\"decisions\":[{{\"id\":\"C1\",\"verdict\":\"drop\",\"reason\":\"Already covered.\"}},{{\"id\":\"C2\",\"verdict\":\"keep\",\"reason\":\"Valid.\"}}]}}'\nelse\n  echo '{}'\nfi\n",
                json!({"findings": findings})
            ),
        );
    }

    fn input(&self, payload: &Value) -> std::path::PathBuf {
        let path = self.scratch.path().join("input.json");
        fs::write(&path, payload.to_string()).unwrap();
        path
    }
}

#[cfg(unix)]
#[test]
fn ai_lint_cache_distinguishes_adaptive_gate_from_explicit_one() {
    let fixture = AiLintCacheFixture::new();
    let [high, _] = fixture.findings();
    let input = fixture.input(&json!({"findings": [high.clone()]}));
    let input = input.to_str().unwrap();
    fixture.fake_provider(&[high]);

    let adaptive = fixture.run(&["--ai-apply", input], None, None);
    assert_eq!(adaptive["funnel"]["verifier_ran"], false);
    assert_eq!(fixture.run(&[], None, None)["cached"], true);
    let explicit = fixture.run(&["--ai-emit-pack"], Some("1"), None);
    assert_eq!(explicit["cache_hit"], false);
    assert_ne!(adaptive["cache_key"], explicit["cache_key"]);
    let verify = fixture.run(&["--ai-emit-verify", input], Some("1"), None);
    assert_eq!(verify["needs_verify"], true);
    assert_eq!(verify["cache_key"], explicit["cache_key"]);
    let ordinary = fixture.run(&[], Some("1"), None);
    assert_eq!(ordinary["cached"], false);
    assert_eq!(ordinary["cache_key"], explicit["cache_key"]);
    assert_eq!(ordinary["funnel"]["verifier_ran"], true);
    assert!(ordinary["findings"].as_array().unwrap().is_empty());
}

#[cfg(unix)]
#[test]
fn ai_lint_cache_preserves_findings_beyond_the_render_cap() {
    let fixture = AiLintCacheFixture::new();
    let findings = fixture.findings();
    fixture.fake_provider(&findings);
    let input = fixture.input(&json!({"findings": findings}));
    for write_args in [vec!["--ai-apply", input.to_str().unwrap()], vec![]] {
        // Both paths can populate the same cache.
        let limited = fixture.run(&write_args, Some("3"), Some("1"));
        assert_eq!(limited["findings"].as_array().unwrap().len(), 1);
        assert_eq!(limited["funnel"]["cap7_dropped"], 1);

        let default = fixture.run(&[], Some("3"), None);
        assert_eq!(default["cached"], true);
        assert_eq!(default["cache_key"], limited["cache_key"]);
        assert_eq!(default["findings"].as_array().unwrap().len(), 2);
        assert_eq!(default["funnel"]["cap7_dropped"], 0);
        let limited_hit = fixture.run(&[], Some("3"), Some("1"));
        assert_eq!(limited_hit["cached"], true);
        assert_eq!(limited_hit["findings"], limited["findings"]);
        fs::remove_dir_all(fixture.scratch.path().join("cache")).unwrap();
    }
}

#[test]
fn saved_batch_report_links_are_validated_in_text_and_json() {
    let repo = tempdir().unwrap();
    let state = tempdir().unwrap();
    init_git_repo(repo.path());
    let batch = "20261205-204344-d982";
    let trusted = "https://runtime.example/r/check-1";
    let untrusted = "https://other.example/r/check-2";
    let batch_dir = state.path().join("batches").join(batch);
    fs::create_dir_all(&batch_dir).unwrap();
    let fake_bin = tempdir().unwrap();
    write_exec_script(
        &fake_bin.path().join("gh"),
        "#!/bin/sh\nif [ \"$1\" = auth ]; then echo ghp_mock_read_token; exit 0; fi\nif [ \"$1\" = api ]; then echo 'octo 4242'; exit 0; fi\nexit 0\n",
    );
    let sys_path = std::env::var("PATH").unwrap_or_default();
    let full_path = format!("{}:{sys_path}", fake_bin.path().display());
    let id1 = "11111111-1111-4111-8111-111111111101";
    let id2 = "11111111-1111-4111-8111-111111111102";
    fs::write(
        batch_dir.join(format!("{id1}.json")),
        serde_json::to_string(&json!({
            "id": id1,
            "requestId": id1,
            "command": "check",
            "state": "passed",
            "report_url": trusted,
            "result": { "passed": true, "checks": [], "failed_checks": [] },
            "usage": { "calls": 1, "accounting_complete": true }
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(
        batch_dir.join(format!("{id2}.json")),
        serde_json::to_string(&json!({
            "id": id2,
            "requestId": id2,
            "command": "check",
            "state": "passed",
            "report_url": untrusted,
            "result": { "passed": true, "checks": [], "failed_checks": [] },
            "usage": { "calls": 1, "accounting_complete": true }
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(
        batch_dir.join("batch.json"),
        serde_json::to_string(&json!({
            "version": 1,
            "batch": batch,
            "root": repo.path(),
            "created_at": "2026-12-05T20:43:44.000Z",
            "files": [],
            "login": "octo",
            "github_login": "octo",
            "origin": "https://runtime.example",
            "report_url": trusted,
            "rows": [
                {
                    "story": "calc",
                    "title": "calc",
                    "test": "tests/calc.json",
                    "state": "passed",
                    "report_url": trusted,
                    "request_ids": [id1],
                    "steps": [],
                    "refusals": [],
                    "failed_checks": [],
                    "all_checks": []
                },
                {
                    "story": "calc2",
                    "title": "calc2",
                    "test": "tests/calc2.json",
                    "state": "passed",
                    "report_url": null,
                    "request_ids": [id2],
                    "steps": [],
                    "refusals": [],
                    "failed_checks": [],
                    "all_checks": []
                }
            ],
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(
        batch_dir.join("summary.json"),
        serde_json::to_string(&json!({
            "report_url": untrusted,
            "rows": [
                {
                    "story": "calc",
                    "title": "calc",
                    "test": "tests/calc.json",
                    "state": "passed",
                    "report_url": trusted,
                    "request_ids": [],
                    "steps": [],
                    "refusals": [],
                    "failed_checks": [],
                    "all_checks": []
                },
                {
                    "story": "calc2",
                    "title": "calc2",
                    "test": "tests/calc2.json",
                    "state": "passed",
                    "report_url": untrusted,
                    "request_ids": [],
                    "steps": [],
                    "refusals": [],
                    "failed_checks": [],
                    "all_checks": []
                }
            ],
        }))
        .unwrap(),
    )
    .unwrap();

    let run = |extra: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(["test", "--read", batch])
            .args(extra)
            .current_dir(repo.path())
            .env("PDD_STATE_DIR", state.path())
            .env("PATH", &full_path)
            .envs(mock_lint::HOSTED_TEST_ENV)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).unwrap()
    };
    let text = run(&[]);
    assert!(text.contains(trusted));
    assert!(!text.contains(untrusted));
    let saved_json: Value = serde_json::from_str(&run(&["--json"])).unwrap();
    assert!(saved_json["report_url"].is_null());
    assert_eq!(saved_json["rows"][0]["report_url"], trusted);
    assert!(saved_json["rows"][1]["report_url"].is_null());
}
