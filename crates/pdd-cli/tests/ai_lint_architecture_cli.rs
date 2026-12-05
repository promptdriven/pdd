//! `pdd lint --ai` reads architecture docs and the graph, keeps adaptive mode on
//! `--diff`, reviews only changed files, and runs the reviewer in the real repo.
#![cfg(unix)]

use serde_json::Value;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

fn git(root: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", "Test")
        .env("GIT_AUTHOR_EMAIL", "test@example.com")
        .env("GIT_COMMITTER_NAME", "Test")
        .env("GIT_COMMITTER_EMAIL", "test@example.com")
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn write(root: &Path, rel: &str, text: &str) {
    let path = root.join(rel);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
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
        "product/architecture.md",
        "# Architecture\n\n## Design rules\n\n- The phone never writes orders.\n",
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
    git(root, &["add", "-A"]);
    git(root, &["commit", "-q", "-m", "base"]);
}

fn run(root: &Path, path_env: &str, home: &Path, args: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(root)
        .env("HOME", home)
        .env("PDD_STATE_DIR", home.join("state"))
        .env("PDD_CACHE_DIR", home.join("cache"))
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", path_env)
        .env_remove("PDD_AI_LINT_MODE")
        .env_remove("PDD_AI_LINT_PROVIDER")
        .output()
        .unwrap();
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn emit_pack_reads_architecture_docs_and_graph_and_busts_cache_on_change() {
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let root = repo.path();
    product_repo(root);
    let path_env = std::env::var("PATH").unwrap_or_default();
    let args = ["lint", "--ai", "--ai-emit-pack", "--json"];

    let (rc, out, err) = run(root, &path_env, home.path(), &args);
    assert_eq!(rc, 0, "{err}");
    let pack: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(pack["mode"], "adaptive");
    let targets: Vec<&str> = pack["targets"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| t["path"].as_str().unwrap())
        .collect();
    assert!(targets.contains(&"product/architecture.md"), "{targets:?}");
    let checklists = pack["checklists"].to_string();
    assert!(checklists.contains("architecture"), "{checklists}");
    let facts = &pack["graph_facts"];
    assert_eq!(facts["architecture_docs"][0], "product/architecture.md");
    assert_eq!(
        facts["architecture"]["cross_part_links"][0]["from"],
        "prompts/phone/app.prompt.md"
    );
    assert_eq!(
        facts["architecture"]["part_contracts"][0]["contracts"][0],
        "contracts/orders.md#order"
    );
    assert!(facts["declared_links"].as_array().unwrap().iter().any(|l| {
        l["from"] == "prompts/phone/app.prompt.md"
            && l["to"][0] == "prompts/server/orders.prompt.md"
    }));
    let prompt = pack["prompt"].as_str().unwrap();
    assert!(prompt.contains("--- CHECKLIST: architecture ---"));
    assert!(prompt.contains("The phone never writes orders."));

    // Same files, same pack.
    let (_, again, _) = run(root, &path_env, home.path(), &args);
    assert_eq!(out, again);

    // An architecture.md edit changes the cache key, even under --diff where
    // it is a linked file rather than a target.
    let diff_args = ["lint", "--ai", "--diff", "main", "--ai-emit-pack", "--json"];
    write(root, "prompts/server/orders.prompt.md", "# Orders\n\nKeep all orders.\n\n## Dependencies\n\n- [Order](../../contracts/orders.md#order)\n");
    let (_, before, _) = run(root, &path_env, home.path(), &diff_args);
    let before: Value = serde_json::from_str(&before).unwrap();
    write(
        root,
        "product/architecture.md",
        "# Architecture\n\n## Design rules\n\n- The server alone writes orders.\n",
    );
    git(root, &["add", "product/architecture.md"]);
    git(root, &["commit", "-q", "-m", "rules"]);
    let (_, after, _) = run(root, &path_env, home.path(), &diff_args);
    let after: Value = serde_json::from_str(&after).unwrap();
    assert_ne!(before["cache_key"], after["cache_key"]);
}

#[test]
fn diff_review_keeps_adaptive_mode_filters_targets_and_runs_in_repo_with_read_tools() {
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let bin = tempdir().unwrap();
    let root = repo.path();
    product_repo(root);
    let record = bin.path().join("record.txt");
    let claude = bin.path().join("claude");
    fs::write(
        &claude,
        format!(
            "#!/bin/sh\npwd > '{rec}'\necho \"$@\" >> '{rec}'\ncat > /dev/null\necho '{{\"findings\":[]}}'\n",
            rec = record.display()
        ),
    )
    .unwrap();
    fs::set_permissions(&claude, fs::Permissions::from_mode(0o755)).unwrap();
    let path_env = format!(
        "{}:{}",
        bin.path().display(),
        std::env::var("PATH").unwrap_or_default()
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
    let (rc, out, err) = run(
        root,
        &path_env,
        home.path(),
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
    let targets: Vec<(String, bool)> = doc["targets"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| {
            (
                t["path"].as_str().unwrap().to_string(),
                t["is_new"].as_bool().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        targets,
        vec![
            ("prompts/phone/app.prompt.md".to_string(), false),
            ("prompts/phone/new.prompt.md".to_string(), true),
        ]
    );
    let checklists = doc["checklists"].to_string();
    assert!(checklists.contains("architecture"), "{checklists}");
    assert!(checklists.contains("design"), "new prompt: {checklists}");

    let recorded = fs::read_to_string(&record).expect("claude ran");
    let mut lines = recorded.lines();
    assert_eq!(
        fs::canonicalize(lines.next().unwrap()).unwrap(),
        fs::canonicalize(root).unwrap()
    );
    assert!(recorded.contains("--tools Read,Glob,Grep"), "{recorded}");
}

#[test]
fn invalid_ai_lint_mode_exits_2() {
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    product_repo(repo.path());
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(["lint", "--ai", "--ai-emit-pack"])
        .current_dir(repo.path())
        .env("HOME", home.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_AI_LINT_MODE", "fast")
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
}

#[test]
fn claude_result_envelope_is_unwrapped_and_architecture_advice_is_kept() {
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let bin = tempdir().unwrap();
    let root = repo.path();
    product_repo(root);
    // Claude `--output-format json` wraps the answer in a result envelope.
    let answer = serde_json::json!({ "findings": [{
        "checklist": "architecture",
        "severity": "medium",
        "file": "product/architecture.md",
        "line": 5,
        "quote": "The phone never writes orders.",
        "message": "No boundary row allows phone to server.",
        "suggestion": "Add a Boundaries row.",
    }]});
    let envelope = serde_json::json!({ "type": "result", "result": answer.to_string() });
    let reply = bin.path().join("reply.json");
    fs::write(&reply, envelope.to_string()).unwrap();
    let claude = bin.path().join("claude");
    fs::write(
        &claude,
        format!("#!/bin/sh\ncat > /dev/null\ncat '{}'\n", reply.display()),
    )
    .unwrap();
    fs::set_permissions(&claude, fs::Permissions::from_mode(0o755)).unwrap();
    let path_env = format!(
        "{}:{}",
        bin.path().display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let (rc, out, err) = run(
        root,
        &path_env,
        home.path(),
        &["lint", "--ai", "--provider", "claude", "--json"],
    );
    assert_eq!(rc, 0, "{err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(doc["funnel"]["raw_candidates"], 1, "{doc}");
    let findings = doc["findings"].as_array().unwrap();
    assert_eq!(findings.len(), 1, "{doc}");
    assert_eq!(findings[0]["checklist"], "architecture");
    assert_eq!(findings[0]["file"], "product/architecture.md");
}
