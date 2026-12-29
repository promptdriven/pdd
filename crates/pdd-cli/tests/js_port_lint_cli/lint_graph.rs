//! `pdd status --graph` end to end through the real binary (#3895, #4370), and `pdd lint --ai` reading
//! architecture docs and the graph summary, keeping adaptive mode on `--diff`, reviewing only
//! changed files and running the reviewer in the real repo (#3897).

use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../test/fixtures/arch-graph")
        .join(name)
}

fn copy_dir(from: &Path, to: &Path) {
    fs::create_dir_all(to).expect("mkdir");
    for entry in fs::read_dir(from).expect("read_dir") {
        let entry = entry.expect("entry");
        let target = to.join(entry.file_name());
        if entry.file_type().expect("type").is_dir() {
            copy_dir(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), &target).expect("copy");
        }
    }
}

fn pdd(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(cwd)
        .env("HOME", cwd)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env_remove("CI")
        .env_remove("GITHUB_ACTIONS")
        .output()
        .expect("run pdd")
}

fn git(cwd: &Path, args: &[&str]) {
    let ok = Command::new("git")
        .args(args)
        .current_dir(cwd)
        .status()
        .expect("git")
        .success();
    assert!(ok, "git {args:?}");
}

#[test]
fn graph_prints_the_fixture_graph_with_and_without_git() {
    let dir = tempfile::tempdir().expect("tempdir");
    copy_dir(&fixture("single-app").join("repo"), dir.path());
    let expected =
        fs::read_to_string(fixture("single-app").join("expected.json")).expect("expected");

    let out = pdd(dir.path(), &["status", "--graph", "--no-git", "--json"]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), expected);

    git(dir.path(), &["init", "-q"]);
    git(dir.path(), &["add", "-A"]);
    let out = pdd(dir.path(), &["status", "--graph"]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), expected);
    assert!(
        !dir.path().join(".pdd/arch-graph.json").exists(),
        "read-only graph must not write .pdd/arch-graph.json"
    );
}

#[test]
fn graph_refuses_targets_and_other_options() {
    let dir = tempfile::tempdir().expect("tempdir");
    for args in [
        &["status", "--graph", "prompts"][..],
        &["status", "--graph", "--files"][..],
        &["status", "--graph", "--changed"][..],
        &["status", "--graph", "--slices"][..],
    ] {
        let out = pdd(dir.path(), args);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(out.stdout.is_empty(), "{args:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(
                "pdd status --graph prints the graph of the whole repository, so it takes no targets. It accepts only --no-git and --json."
            ),
            "{args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let bad_no_git = pdd(dir.path(), &["status", "--no-git"]);
    assert_eq!(bad_no_git.status.code(), Some(2));
    assert!(bad_no_git.stdout.is_empty());
    assert!(
        String::from_utf8_lossy(&bad_no_git.stderr)
            .contains("Use --no-git with pdd status --graph."),
        "{}",
        String::from_utf8_lossy(&bad_no_git.stderr)
    );

    for retired in [
        &["lint", "--graph"][..],
        &["lint", "--no-git", "--graph"][..],
        &["lint", "--graph", "--fix"][..],
        &["help", "lint", "--graph"][..],
    ] {
        let out = pdd(dir.path(), retired);
        assert_eq!(out.status.code(), Some(2), "{retired:?}");
        assert!(out.stdout.is_empty(), "{retired:?}");
        assert_eq!(
            String::from_utf8_lossy(&out.stderr),
            "pdd lint --graph was removed. Run pdd status --graph instead.\n",
            "{retired:?}"
        );
    }

    // After `--`, `--graph` stays a literal operand rather than triggering the removed-flag pointer.
    let literal_operand = pdd(dir.path(), &["lint", "--", "--graph"]);
    assert!(
        !String::from_utf8_lossy(&literal_operand.stderr).contains("pdd lint --graph was removed"),
        "literal `-- --graph` must not trigger removed-flag refusal: {literal_operand:?}"
    );

    let status_help = pdd(dir.path(), &["status", "--help"]);
    assert_eq!(status_help.status.code(), Some(0));
    assert!(status_help.stderr.is_empty());
    let status_stdout = String::from_utf8_lossy(&status_help.stdout);
    assert!(
        status_stdout.contains("pdd status --graph") && status_stdout.contains("--no-git"),
        "{status_stdout}"
    );

    let lint_help = pdd(dir.path(), &["lint", "--help"]);
    assert_eq!(lint_help.status.code(), Some(0));
    assert!(lint_help.stderr.is_empty());
    let lint_stdout = String::from_utf8_lossy(&lint_help.stdout);
    assert!(!lint_stdout.contains("--graph"), "{lint_stdout}");
}

fn write(root: &Path, rel: &str, text: &str) {
    let path = root.join(rel);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn commit_all(root: &Path, message: &str) {
    for args in [
        &[
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.com",
            "add",
            "-A",
        ][..],
        &[
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.com",
            "commit",
            "-q",
            "-m",
            message,
        ][..],
    ] {
        git(root, args);
    }
}

fn product_repo(root: &Path) {
    git(root, &["init", "-q", "-b", "main"]);
    write(
        root,
        "product/map.md",
        "# Shop: map\n\nSize: medium\n\n## Parts\n\n| Part | Folder | What it is |\n|---|---|---|\n| phone | prompts/phone | Orders. |\n| server | prompts/server | Keeps orders. |\n",
    );
    write(
        root,
        "product/plan.md",
        "# Shop: plan\n\n## Boundaries\n| From | To | What crosses | Contract |\n|---|---|---|---|\n| phone | server | order_in | contracts/orders.md |\n",
    );
    write(
        root,
        "product/architecture.md",
        "# Architecture\n\n## Design rules\n\n- The phone never writes orders.\n",
    );
    write(
        root,
        "prompts/server/architecture.md",
        "# Server notes\n\nThe server listens on port 8080.\n",
    );
    write(
        root,
        "contracts/orders.md",
        "# Orders\n\n## Records\n\n### Order\nWriter: server.\n",
    );
    write(
        root,
        "prompts/server/orders.prompt.md",
        "# Orders\n\nKeep orders.\n\n## Dependencies\n\n- [Order](../../contracts/orders.md#order)\n",
    );
    write(
        root,
        "prompts/phone/app.prompt.md",
        "# App\n\nShow orders.\n\n## Dependencies\n\n- [Orders](../server/orders.prompt.md)\n",
    );
    commit_all(root, "base");
}

fn run_ai(root: &Path, home: &Path, path_env: &str, args: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(root)
        .env("HOME", home)
        .env("PDD_STATE_DIR", home.join("state"))
        .env("PDD_CACHE_DIR", home.join("cache"))
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", path_env)
        .env_remove("CI")
        .env_remove("GITHUB_ACTIONS")
        .env_remove("PDD_AI_LINT_MODE")
        .env_remove("PDD_AI_LINT_PROVIDER")
        .env_remove("PDD_LINT_AGENT")
        .output()
        .expect("run pdd");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn target_paths(doc: &Value) -> Vec<(String, bool)> {
    doc["targets"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| {
            (
                t["path"].as_str().unwrap().to_string(),
                t["is_new"].as_bool().unwrap(),
            )
        })
        .collect()
}

#[test]
fn ai_pack_reads_architecture_docs_and_graph_and_busts_cache_on_change() {
    let repo = tempfile::tempdir().unwrap();
    let home = tempfile::tempdir().unwrap();
    let root = repo.path();
    product_repo(root);
    let path_env = std::env::var("PATH").unwrap_or_default();
    let args = ["lint", "--ai", "--ai-emit-pack", "--json"];

    let (rc, out, err) = run_ai(root, home.path(), &path_env, &args);
    assert_eq!(rc, 0, "{err}");
    let pack: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(pack["mode"], "adaptive");
    let targets: Vec<String> = target_paths(&pack).into_iter().map(|t| t.0).collect();
    for doc in ["product/architecture.md", "prompts/server/architecture.md"] {
        assert!(targets.iter().any(|t| t == doc), "{targets:?}");
    }
    assert!(pack["checklists"].to_string().contains("contracts"));
    let facts = &pack["graph_facts"];
    assert_eq!(
        facts["architecture_docs"],
        serde_json::json!(["product/architecture.md", "prompts/server/architecture.md"])
    );
    let arch = &facts["architecture"];
    assert_eq!(
        arch["cross_part_links"][0]["from"],
        "prompts/phone/app.prompt.md"
    );
    assert_eq!(arch["cross_part_links"][0]["to_part"], "server");
    assert_eq!(arch["part_contracts"][0]["part"], "server");
    assert_eq!(
        arch["part_contracts"][0]["contracts"][0],
        "contracts/orders.md#order"
    );
    assert_eq!(arch["boundaries"][0]["contract"], "contracts/orders.md");
    let prompt = pack["prompt"].as_str().unwrap();
    assert!(prompt.contains("--- CHECKLIST: contracts ---"));
    assert!(prompt.contains("adb reverse"));
    assert!(prompt.contains("The phone never writes orders."));

    // Same files, same pack.
    let (_, again, _) = run_ai(root, home.path(), &path_env, &args);
    assert_eq!(out, again);

    // With one prompt as the target the architecture doc is a linked file, not a target: an
    // edit to it still changes the cache key.
    let one = [
        "lint",
        "--ai",
        "prompts/server/orders.prompt.md",
        "--ai-emit-pack",
        "--json",
    ];
    let (_, before, _) = run_ai(root, home.path(), &path_env, &one);
    let before: Value = serde_json::from_str(&before).unwrap();
    assert_eq!(
        target_paths(&before),
        vec![("prompts/server/orders.prompt.md".to_string(), false)]
    );
    write(
        root,
        "product/architecture.md",
        "# Architecture\n\n## Design rules\n\n- The server alone writes orders.\n",
    );
    let (_, after, _) = run_ai(root, home.path(), &path_env, &one);
    let after: Value = serde_json::from_str(&after).unwrap();
    assert_eq!(target_paths(&after), target_paths(&before));
    assert_ne!(before["cache_key"], after["cache_key"]);
}

#[cfg(unix)]
fn fake_claude(dir: &Path, script: &str) -> String {
    let claude = dir.join("claude");
    crate::test_executable::write_executable(&claude, script, 0o755);
    format!(
        "{}:{}",
        dir.display(),
        std::env::var("PATH").unwrap_or_default()
    )
}

#[cfg(unix)]
#[test]
fn ai_diff_keeps_adaptive_mode_reviews_changed_files_in_the_repo_with_read_tools() {
    let repo = tempfile::tempdir().unwrap();
    let home = tempfile::tempdir().unwrap();
    let bin = tempfile::tempdir().unwrap();
    let root = repo.path();
    product_repo(root);
    let record = bin.path().join("record.txt");
    let path_env = fake_claude(
        bin.path(),
        &format!(
            "#!/bin/sh\npwd > '{rec}'\necho \"$@\" >> '{rec}'\ncat > /dev/null\necho '{{\"findings\":[]}}'\n",
            rec = record.display()
        ),
    );

    // One changed prompt, one new prompt, one changed contract.
    write(
        root,
        "prompts/phone/app.prompt.md",
        "# App\n\nShow every order.\n\n## Dependencies\n\n- [Orders](../server/orders.prompt.md)\n",
    );
    write(
        root,
        "prompts/phone/new.prompt.md",
        "# New\n\nA new screen.\n",
    );
    write(
        root,
        "contracts/orders.md",
        "# Orders\n\n## Records\n\n### Order\nWriter: server. Saved.\n",
    );
    let (rc, out, err) = run_ai(
        root,
        home.path(),
        &path_env,
        &[
            "lint",
            "--ai",
            "--diff",
            "main",
            "--provider",
            "claude",
            "--json",
        ],
    );
    assert_eq!(rc, 0, "{err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(doc["mode"], "adaptive", "{doc}");
    assert_eq!(
        target_paths(&doc),
        vec![
            ("prompts/phone/app.prompt.md".to_string(), false),
            ("prompts/phone/new.prompt.md".to_string(), true),
        ]
    );
    let checklists = doc["checklists"].to_string();
    assert!(checklists.contains("contracts"), "{checklists}");
    assert!(
        !checklists.contains("design"),
        "design checklist removed: {checklists}"
    );

    let recorded = fs::read_to_string(&record).expect("claude ran");
    let first = recorded.lines().next().unwrap();
    assert_eq!(
        fs::canonicalize(first).unwrap(),
        fs::canonicalize(root).unwrap()
    );
    assert!(recorded.contains("--tools Read,Glob,Grep"), "{recorded}");
}

#[cfg(unix)]
#[test]
fn ai_claude_envelope_is_unwrapped_and_architecture_advice_keeps_without_a_second_quote() {
    let repo = tempfile::tempdir().unwrap();
    let home = tempfile::tempdir().unwrap();
    let bin = tempfile::tempdir().unwrap();
    let root = repo.path();
    product_repo(root);
    // Claude `--output-format json` wraps the answer in a result envelope. The second quote
    // points at text that is not in the file: the finding stays, without it.
    let answer = serde_json::json!({ "findings": [{
        "checklist": "contracts",
        "severity": "medium",
        "file": "product/architecture.md",
        "line": 5,
        "quote": "The phone never writes orders.",
        "cross_file": "product/plan.md",
        "cross_file_line": 3,
        "cross_file_quote": "text that is not in the plan",
        "message": "No prompt models how the phone sends orders.",
        "suggestion": "Link contracts/orders.md from the phone prompt.",
    }]});
    let envelope = serde_json::json!({ "type": "result", "result": answer.to_string() });
    let reply = bin.path().join("reply.json");
    fs::write(&reply, envelope.to_string()).unwrap();
    let path_env = fake_claude(
        bin.path(),
        &format!("#!/bin/sh\ncat > /dev/null\ncat '{}'\n", reply.display()),
    );
    let (rc, out, err) = run_ai(
        root,
        home.path(),
        &path_env,
        &["lint", "--ai", "--provider", "claude", "--json"],
    );
    assert_eq!(rc, 0, "{err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    let findings = doc["findings"].as_array().unwrap();
    assert_eq!(findings.len(), 1, "{doc}");
    assert_eq!(findings[0]["checklist"], "contracts");
    assert_eq!(findings[0]["file"], "product/architecture.md");
    assert!(findings[0]["cross_file"].is_null(), "{doc}");
}
