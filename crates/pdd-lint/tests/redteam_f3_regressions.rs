use pdd_lint::runner::{
    run_local_lint_buffered, run_local_lint_buffered_with_mode, LocalLintRequest,
};
use serde_json::{json, Value};
use std::fs;
use std::path::Path;
use std::process::Command;

fn git(root: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", "Test")
        .env("GIT_AUTHOR_EMAIL", "test@example.com")
        .env("GIT_COMMITTER_NAME", "Test")
        .env("GIT_COMMITTER_EMAIL", "test@example.com")
        .output()
        .expect("git");
    assert!(
        out.status.success(),
        "git {:?} failed: {}",
        args,
        String::from_utf8_lossy(&out.stderr)
    );
}

fn init_repo(root: &Path) {
    git(root, &["init", "-q", "-b", "main"]);
}

fn commit_all(root: &Path, msg: &str) {
    git(root, &["add", "-A"]);
    git(root, &["commit", "-q", "-m", msg]);
}

#[test]
fn r03_targeted_story_local_lint_catches_transitive_prompt_hard_error() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    init_repo(root);
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();

    fs::write(
        root.join("prompts/dep-broken.prompt.md"),
        "# Dep Broken\n\nTransitive broken dependency.\n\n## Dependencies\n\n- [Missing](missing.prompt.md)\n",
    )
    .unwrap();
    fs::write(
        root.join("prompts/entry.prompt.md"),
        "# Entry\n\nCalls dep.\n\n## Dependencies\n\n- [Dep](dep-broken.prompt.md)\n",
    )
    .unwrap();
    fs::write(
        root.join("user_stories/trans.md"),
        "# Transitive chain\n\nAs a buyer, I want checkout confirmed, so that I get a receipt.\n\n## Acceptance criteria\n\n1. Checkout prints \"Done\".\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/trans.json"),
        serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/trans.md",
            "criteria": [{ "id": "AC1", "text": "Checkout prints \"Done\"." }],
            "initial_world": {},
            "simulation": {},
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/entry.prompt.md",
                "operation": "checkout",
                "input": {},
                "checks": [{ "criterion_id": "AC1", "target": "result", "path": "/status", "op": "equals", "value": "Done" }]
            }]
        }))
        .unwrap(),
    )
    .unwrap();
    commit_all(root, "transitive custom error");

    let words = vec!["user_stories/trans.md".to_string()];

    // 1. Explicit `--local` text mode (matches story-lint-scope-3642.test.mjs:744-746)
    let mut out = String::new();
    let mut err = String::new();
    let rc = run_local_lint_buffered_with_mode(
        &LocalLintRequest {
            cwd: root,
            words: &words,
            json: false,
            diff: false,
            base_ref: None,
            run_commands: false,
            trust_working_tree: false,
            include_svg: true,
            config: None,
            workspace_policy: None,
        },
        false,
        true,
        &mut out,
        &mut err,
    );
    assert_eq!(rc, 1, "expected exit 1, out={out} err={err}");
    assert!(
        err.contains("prompts/dep-broken.prompt.md") && err.contains("[broken-dependency-link]"),
        "expected transitive error on stderr, got err={err}"
    );

    // 2. Explicit `--local --json` mode
    let mut j_out = String::new();
    let mut j_err = String::new();
    let j_rc = run_local_lint_buffered_with_mode(
        &LocalLintRequest {
            cwd: root,
            words: &words,
            json: true,
            diff: false,
            base_ref: None,
            run_commands: false,
            trust_working_tree: false,
            include_svg: true,
            config: None,
            workspace_policy: None,
        },
        false,
        true,
        &mut j_out,
        &mut j_err,
    );
    assert_eq!(j_rc, 1, "j_out={j_out} j_err={j_err}");
    let j_doc: Value = serde_json::from_str(&j_out).expect("json");
    assert_eq!(j_doc["ok"], false);
    assert_eq!(j_doc["exit_code"], 1);
    assert_eq!(j_doc["state"], "partial");
    assert!(
        j_doc["problems"].as_array().unwrap().iter().any(|p| p
            .as_str()
            .is_some_and(|s| s.contains("broken-dependency-link"))),
        "expected transitive error in problems: {j_doc}"
    );

    // 3. Plain `pdd lint user_stories/trans.md` (without `--local`) also catches it
    let mut p_out = String::new();
    let mut p_err = String::new();
    let p_rc = run_local_lint_buffered(
        &LocalLintRequest {
            cwd: root,
            words: &words,
            json: false,
            diff: false,
            base_ref: None,
            run_commands: false,
            trust_working_tree: false,
            include_svg: true,
            config: None,
            workspace_policy: None,
        },
        false,
        &mut p_out,
        &mut p_err,
    );
    assert_eq!(p_rc, 1, "p_out={p_out} p_err={p_err}");
    assert!(p_err.contains("broken-dependency-link"));
}

#[test]
fn r09_and_r10_partial_local_lint_schema_and_three_oversized_rules() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    init_repo(root);
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("contracts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();

    // 1. Oversized prompt (>500 lines) and elevated oversized prompt (>1000 lines)
    let mut p_mid = String::from(
        "# Mid Prompt\n\n## Dependencies\n\n- [Big Contract](../contracts/big.md)\n\n",
    );
    for i in 1..=510 {
        p_mid.push_str(&format!("Rule line {i}.\n"));
    }
    fs::write(root.join("prompts/mid.prompt.md"), p_mid).unwrap();

    let mut p_elev = String::from("# Elevated Prompt\n\n## Dependencies\n\nNone.\n\n");
    for i in 1..=1010 {
        p_elev.push_str(&format!("Spec line {i}.\n"));
    }
    fs::write(root.join("prompts/elev.prompt.md"), p_elev).unwrap();

    // 2. Contract > 48 KiB (52 KiB) for large Story closure rule
    let big_contract = format!("# Big Contract\n\n{}", "x".repeat(52 * 1024));
    fs::write(root.join("contracts/big.md"), big_contract).unwrap();

    // 3. 17-step Story scenario (exceeds 15-step limit AND reaches >48 KiB contract!)
    fs::write(
        root.join("user_stories/big-story.md"),
        "# Big Story\n\nAs a clerk, I want steps validated, so that totals match.\n\n## Acceptance criteria\n\n1. All 17 steps succeed.\n",
    )
    .unwrap();
    let steps: Vec<Value> = (1..=17)
        .map(|i| {
            json!({
                "step_id": format!("s{i}"),
                "entry_path": "prompts/mid.prompt.md",
                "operation": "run",
                "input": {},
                "checks": [{
                    "criterion_id": "AC1",
                    "target": "result",
                    "path": "/ok",
                    "op": "equals",
                    "value": true
                }]
            })
        })
        .collect();
    fs::write(
        root.join("tests/big-story.json"),
        serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/big-story.md",
            "criteria": [{ "id": "AC1", "text": "All 17 steps succeed." }],
            "initial_world": {},
            "steps": steps
        }))
        .unwrap(),
    )
    .unwrap();
    commit_all(root, "oversized fixtures");

    // Explicit `--local --json` must emit the exact 14-key `state: "partial"` envelope
    let mut out = String::new();
    let mut err = String::new();
    let rc = run_local_lint_buffered_with_mode(
        &LocalLintRequest {
            cwd: root,
            words: &[],
            json: true,
            diff: false,
            base_ref: None,
            run_commands: true,
            trust_working_tree: false,
            include_svg: true,
            config: None,
            workspace_policy: None,
        },
        false,
        true,
        &mut out,
        &mut err,
    );
    assert_eq!(rc, 0, "out={out} err={err}");
    let doc: Value = serde_json::from_str(&out).expect("json");
    let mut keys: Vec<&str> = doc
        .as_object()
        .unwrap()
        .keys()
        .map(String::as_str)
        .collect();
    keys.sort();
    assert_eq!(
        keys,
        vec![
            "batch",
            "exit_code",
            "lint_state",
            "local_only",
            "local_scope",
            "problems",
            "reason",
            "repo",
            "report_url",
            "rows",
            "schema_version",
            "state",
            "summary_line",
            "warnings",
        ]
    );
    assert_eq!(doc["state"], "partial");
    assert_eq!(doc["lint_state"], "partial");
    assert_eq!(doc["local_only"], true);
    assert_eq!(doc["reason"]["code"], "local-only");
    assert!(doc["summary_line"]
        .as_str()
        .unwrap()
        .starts_with("partial:"));
    assert_eq!(
        doc["local_scope"]["prompts"],
        json!(["prompts/elev.prompt.md", "prompts/mid.prompt.md"])
    );
    assert_eq!(doc["local_scope"]["tests"], json!([]));

    let warnings: Vec<&str> = doc["warnings"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(Value::as_str)
        .collect();
    assert!(
        warnings
            .iter()
            .any(|w| w.starts_with("Warning: oversized prompt: prompts/mid.prompt.md")),
        "missing oversized prompt warning: {warnings:?}"
    );
    assert!(
        warnings
            .iter()
            .any(|w| w.starts_with("Warning: oversized prompt (elevated): prompts/elev.prompt.md")),
        "missing elevated oversized prompt warning: {warnings:?}"
    );
    assert!(
        warnings.iter().any(|w| w
            .starts_with("Warning: oversized Story: user_stories/big-story.md")
            && w.contains("17 scenario steps (limit: 15)")),
        "missing oversized Story warning: {warnings:?}"
    );
    assert!(
        warnings.iter().any(|w| w
            .starts_with("Warning: large Story closure: user_stories/big-story.md")
            && w.contains("KiB of referenced contracts (limit: 48 KiB)")),
        "missing large Story closure warning: {warnings:?}"
    );
}

#[test]
fn p1_9c_invalid_short_operator_emits_one_error_zero_warnings() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    init_repo(root);
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();

    fs::write(root.join("prompts/app.prompt.md"), "# App\n\nRuns.\n").unwrap();
    fs::write(
        root.join("user_stories/app.md"),
        "# App\n\nAs a clerk, I want status checked, so that failures stop.\n\n## Acceptance criteria\n\n1. Returns ok.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/app.json"),
        serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/app.prompt.md",
            "steps": [{
                "id": "s1",
                "op": "run",
                "input": {},
                "checks": { "1": [["result", "/ok", "eq", true]] }
            }]
        }))
        .unwrap(),
    )
    .unwrap();
    commit_all(root, "invalid eq op");

    let mut out = String::new();
    let mut err = String::new();
    let rc = run_local_lint_buffered(
        &LocalLintRequest {
            cwd: root,
            words: &[],
            json: true,
            diff: false,
            base_ref: None,
            run_commands: false,
            trust_working_tree: false,
            include_svg: true,
            config: None,
            workspace_policy: None,
        },
        false,
        &mut out,
        &mut err,
    );
    assert_eq!(rc, 1, "out={out} err={err}");
    let doc: Value = serde_json::from_str(&out).expect("json");
    assert_eq!(doc["problems"].as_array().unwrap().len(), 1);
    assert_eq!(
        doc["warnings"].as_array().unwrap().len(),
        0,
        "must not double-count invalid operator as a warning: {doc}"
    );
}

#[test]
fn wave_c_item6_lint_local_json_broken_story_returns_rc4_and_single_bogus_op_warning() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    init_repo(root);
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();

    fs::write(
        root.join("prompts/app.prompt.md"),
        "# App\n\nReturn `{ ok: true }` from `run()`.\n\n## Dependencies\n\nNone.\n",
    )
    .unwrap();
    fs::write(
        root.join("user_stories/broken-story.md"),
        "# Broken Story\n\nAs a clerk, I want status checked, so that failures stop.\n\n## Acceptance criteria\n\n1. Returns ok.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/broken-story.json"),
        serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/app.prompt.md",
            "steps": [{
                "id": "s1",
                "op": "run",
                "input": {},
                "checks": { "1": [["result", "/ok", "bogus_op", true]] }
            }]
        }))
        .unwrap(),
    )
    .unwrap();
    commit_all(root, "broken story bogus_op");

    let words = vec!["broken-story".to_string()];
    let mut out = String::new();
    let mut err = String::new();
    let rc = run_local_lint_buffered_with_mode(
        &LocalLintRequest {
            cwd: root,
            words: &words,
            json: true,
            diff: false,
            base_ref: None,
            run_commands: false,
            trust_working_tree: false,
            include_svg: true,
            config: None,
            workspace_policy: None,
        },
        false,
        true,
        &mut out,
        &mut err,
    );
    assert_eq!(
        rc, 4,
        "expected rc=4 on broken-story --local, out={out} err={err}"
    );
    let doc: Value = serde_json::from_str(&out).expect("json");
    assert_eq!(doc["exit_code"], 4);
    assert_eq!(doc["problems"].as_array().unwrap().len(), 1);
    let bogus_warnings: Vec<&str> = doc["warnings"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(Value::as_str)
        .filter(|w| w.contains("bogus_op"))
        .collect();
    assert_eq!(
        bogus_warnings.len(),
        1,
        "expected exactly 1 bogus_op warning without duplication, got: {bogus_warnings:?}"
    );
    assert!(
        !bogus_warnings
            .iter()
            .any(|w| w.contains("compact scenario compile failed")),
        "duplicate svg-layout refusal must not leak into lint --local warnings: {bogus_warnings:?}"
    );
}

#[cfg(unix)]
#[test]
fn wave_c_item10_cdp_child_fd_wiring_handles_aliasing_and_swapped_fds() {
    use pdd_lint::ui::screen_compare::wire_cdp_child_fds;
    use std::io::{Read, Write};
    use std::os::unix::io::FromRawFd;
    use std::os::unix::process::CommandExt;

    // Exercise all 3 dangerous fd placements in a child `pre_exec`:
    // (a) child_w == 3, child_r == 5 (classic alias bug)
    // (b) child_r == 4, child_w == 3 (full 3<->4 swap)
    // (c) child_r == 3, child_w == 4 with FD_CLOEXEC set (must clear FD_CLOEXEC!)
    for (label, target_r, target_w) in [
        ("alias-w-on-3", 5, 3),
        ("swap-3-and-4", 4, 3),
        ("in-place-cloexec", 3, 4),
    ] {
        let mut to_child = [0i32; 2];
        let mut from_child = [0i32; 2];
        unsafe {
            assert_eq!(libc::pipe(to_child.as_mut_ptr()), 0);
            assert_eq!(libc::pipe(from_child.as_mut_ptr()), 0);
        }
        let child_r_orig = to_child[0];
        let parent_w_fd = to_child[1];
        let parent_r_fd = from_child[0];
        let child_w_orig = from_child[1];

        let mut cmd = Command::new("/bin/sh");
        cmd.args(["-c", "read line <&3; printf 'ECHO:%s\\n' \"$line\" >&4"]);
        unsafe {
            cmd.pre_exec(move || {
                libc::close(parent_w_fd);
                libc::close(parent_r_fd);
                // Stage child_r_orig & child_w_orig into the exact adversarial fds >= 3.
                let tmp_r = libc::fcntl(child_r_orig, libc::F_DUPFD, 10);
                let tmp_w = libc::fcntl(child_w_orig, libc::F_DUPFD, 10);
                libc::close(child_r_orig);
                libc::close(child_w_orig);
                if libc::dup2(tmp_r, target_r) < 0 || libc::dup2(tmp_w, target_w) < 0 {
                    return Err(std::io::Error::last_os_error());
                }
                libc::close(tmp_r);
                libc::close(tmp_w);
                if target_r == 3 && target_w == 4 {
                    libc::fcntl(target_r, libc::F_SETFD, libc::FD_CLOEXEC);
                    libc::fcntl(target_w, libc::F_SETFD, libc::FD_CLOEXEC);
                }
                wire_cdp_child_fds(target_r, target_w)
            });
        }
        let mut child = cmd.spawn().expect("spawn sh");
        unsafe {
            libc::close(child_r_orig);
            libc::close(child_w_orig);
        }
        let mut pw = unsafe { fs::File::from_raw_fd(parent_w_fd) };
        let mut pr = unsafe { fs::File::from_raw_fd(parent_r_fd) };
        pw.write_all(format!("ping-{label}\n").as_bytes()).unwrap();
        drop(pw);
        let mut reply = String::new();
        pr.read_to_string(&mut reply).unwrap();
        let status = child.wait().unwrap();
        assert!(status.success(), "{label}: child failed with {status:?}");
        assert_eq!(reply, format!("ECHO:ping-{label}\n"), "case {label}");
    }
}
