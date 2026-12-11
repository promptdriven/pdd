//! Integration tests for Git-only mechanical prompt↔code staleness warnings (#3912):
//! - `pdd status --stale` (human + `--json`, warning-only exit 0)
//! - Offline `pdd lint` `[prompt-code-stale]` warning (warning-only exit 0)
//! - Zero lockfiles (`pdd.lock.json`), untouched `pdd-bindings.json` v1, and graceful fail-open
//!   outside Git or on an unborn HEAD.

use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

fn git(root: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .args(["-c", "core.hooksPath=/dev/null"])
        .args(args)
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", "Tester")
        .env("GIT_AUTHOR_EMAIL", "tester@example.com")
        .env("GIT_COMMITTER_NAME", "Tester")
        .env("GIT_COMMITTER_EMAIL", "tester@example.com")
        .output()
        .expect("spawn git");
    assert!(
        out.status.success(),
        "git {:?} failed: {}",
        args,
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn write_file(root: &Path, rel: &str, content: &str) {
    let full = root.join(rel);
    if let Some(parent) = full.parent() {
        fs::create_dir_all(parent).expect("mkdirs");
    }
    fs::write(full, content).expect("write file");
}

fn run_pdd_bin(cwd: &Path, args: &[&str]) -> (i32, String, String) {
    let bin = env!("CARGO_BIN_EXE_pdd");
    let out = Command::new(bin)
        .args(args)
        .current_dir(cwd)
        .output()
        .expect("spawn pdd bin");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn setup_bound_repo() -> (tempfile::TempDir, String) {
    let dir = tempdir().expect("tempdir");
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);

    write_file(
        root,
        "prompts/calc.prompt.md",
        "# Calculator\n\nAdds two integers.\n\n## Dependencies\n\nNone.\n",
    );
    write_file(
        root,
        "src/calc.js",
        "// Prompt: prompts/calc.prompt.md\n\nexport function add(a, b) { return a + b; }\n",
    );
    write_file(
        root,
        "prompts/config.prompt.md",
        "# Config\n\nHolds app defaults.\n\n## Dependencies\n\nNone.\n",
    );
    write_file(root, "src/config.js", "export const PORT = 3000;\n");

    let bindings_v1 = r#"{
  "schema_version": "pdd.bindings.v1",
  "modules": [
    {
      "module": "src/config.js",
      "prompt": "prompts/config.prompt.md"
    }
  ]
}
"#;
    write_file(root, "pdd-bindings.json", bindings_v1);

    git(root, &["add", "."]);
    git(
        root,
        &["commit", "-q", "-m", "initial bound prompt and code"],
    );
    (dir, bindings_v1.to_string())
}

#[test]
fn same_commit_bound_pairs_are_fresh_with_zero_lockfiles() {
    let (dir, bindings_v1) = setup_bound_repo();
    let root = dir.path();

    let (rc_text, out_text, err_text) = run_pdd_bin(root, &["status", "--stale"]);
    assert_eq!(rc_text, 0, "out={out_text} err={err_text}");
    assert!(
        out_text.contains("0 stale pairs") && out_text.contains("2 bound pairs checked"),
        "expected clean 0 stale pairs output, got: {out_text}"
    );
    assert!(err_text.is_empty(), "unexpected stderr: {err_text}");

    let (rc_json, out_json, err_json) = run_pdd_bin(root, &["status", "--stale", "--json"]);
    assert_eq!(rc_json, 0, "out={out_json} err={err_json}");
    let doc: Value = serde_json::from_str(&out_json).expect("valid status json");
    assert_eq!(doc["schema_version"], "pdd.status.v1");
    assert_eq!(doc["stale_checked_pairs"], 2);
    assert_eq!(doc["stale"].as_array().expect("stale array").len(), 0);

    let (rc_lint, out_lint, err_lint) = run_pdd_bin(root, &["lint", "--json"]);
    assert_eq!(rc_lint, 0, "out={out_lint} err={err_lint}");
    let lint_doc: Value = serde_json::from_str(&out_lint).expect("valid lint json");
    assert!(
        !lint_doc["findings"]
            .as_array()
            .expect("findings")
            .iter()
            .any(|f| f["code"] == "prompt-code-stale"),
        "expected 0 prompt-code-stale warnings on same-commit repo: {lint_doc}"
    );

    assert!(
        !root.join("pdd.lock.json").exists(),
        "must never create pdd.lock.json"
    );
    assert_eq!(
        fs::read_to_string(root.join("pdd-bindings.json")).unwrap(),
        bindings_v1,
        "pdd-bindings.json v1 must stay untouched"
    );
}

#[test]
fn prompt_newer_than_code_warns_and_exits_zero_in_status_and_lint() {
    let (dir, bindings_v1) = setup_bound_repo();
    let root = dir.path();
    let base_short = git(root, &["rev-parse", "--short=7", "HEAD"]);

    write_file(
        root,
        "prompts/calc.prompt.md",
        "# Calculator\n\nAdds and subtracts two integers.\n\n## Dependencies\n\nNone.\n",
    );
    git(root, &["add", "prompts/calc.prompt.md"]);
    git(root, &["commit", "-q", "-m", "update calc prompt only"]);
    let head_short = git(root, &["rev-parse", "--short=7", "HEAD"]);

    let (rc_text, out_text, err_text) = run_pdd_bin(root, &["status", "--stale"]);
    assert_eq!(rc_text, 0, "status --stale must be warning-only exit 0");
    assert!(
        out_text.contains("prompt-newer-than-code")
            && out_text.contains("prompts/calc.prompt.md")
            && out_text.contains("src/calc.js")
            && out_text.contains("pdd test --target both"),
        "unexpected status --stale text output: {out_text}"
    );
    assert!(err_text.is_empty(), "unexpected stderr: {err_text}");

    let (rc_json, out_json, err_json) = run_pdd_bin(root, &["status", "--stale", "--json"]);
    assert_eq!(rc_json, 0, "out={out_json} err={err_json}");
    let doc: Value = serde_json::from_str(&out_json).expect("valid status json");
    let stale = doc["stale"].as_array().expect("stale array");
    assert_eq!(stale.len(), 1, "expected 1 stale pair: {doc}");
    assert_eq!(stale[0]["prompt"], "prompts/calc.prompt.md");
    assert_eq!(stale[0]["code"], "src/calc.js");
    assert_eq!(stale[0]["direction"], "prompt-newer-than-code");
    assert_eq!(stale[0]["prompt_commit"], head_short);
    assert_eq!(stale[0]["code_commit"], base_short);

    // Offline `pdd lint` emits a warning-only [prompt-code-stale] and exits 0.
    let (rc_lint, out_lint, err_lint) = run_pdd_bin(root, &["lint", "--json"]);
    assert_eq!(rc_lint, 0, "lint must exit 0 on warning-only staleness");
    assert!(err_lint.is_empty(), "unexpected lint stderr: {err_lint}");
    let lint_doc: Value = serde_json::from_str(&out_lint).expect("valid lint json");
    assert_eq!(lint_doc["ok"], true);
    let stale_findings: Vec<&Value> = lint_doc["findings"]
        .as_array()
        .expect("findings")
        .iter()
        .filter(|f| f["code"] == "prompt-code-stale")
        .collect();
    assert_eq!(stale_findings.len(), 1, "lint_doc={lint_doc}");
    assert_eq!(stale_findings[0]["severity"], "warn");
    assert_eq!(stale_findings[0]["path"], "src/calc.js");
    assert!(
        stale_findings[0]["message"]
            .as_str()
            .unwrap_or("")
            .contains("prompt-newer-than-code"),
        "finding={}",
        stale_findings[0]
    );

    // `pdd lint --no-git` skips Git-history staleness cleanly.
    let (rc_nogit, out_nogit, _) = run_pdd_bin(root, &["lint", "--no-git", "--json"]);
    assert_eq!(rc_nogit, 0);
    let nogit_doc: Value = serde_json::from_str(&out_nogit).expect("valid json");
    assert!(
        !nogit_doc["findings"]
            .as_array()
            .expect("findings")
            .iter()
            .any(|f| f["code"] == "prompt-code-stale"),
        "--no-git must not run git staleness checks: {nogit_doc}"
    );

    // Zero lockfiles created & pdd-bindings.json v1 untouched.
    assert!(!root.join("pdd.lock.json").exists());
    assert_eq!(
        fs::read_to_string(root.join("pdd-bindings.json")).unwrap(),
        bindings_v1
    );
}

#[test]
fn code_newer_than_prompt_warns_and_exits_zero_for_bindings_and_headers() {
    let (dir, _bindings_v1) = setup_bound_repo();
    let root = dir.path();
    let base_short = git(root, &["rev-parse", "--short=7", "HEAD"]);

    // Edit bound module via pdd-bindings.json in a newer commit without updating its prompt.
    write_file(root, "src/config.js", "export const PORT = 8080;\n");
    git(root, &["add", "src/config.js"]);
    git(root, &["commit", "-q", "-m", "bump port in config.js only"]);
    let head_short = git(root, &["rev-parse", "--short=7", "HEAD"]);

    let (rc_json, out_json, _) = run_pdd_bin(root, &["status", "--stale", "--json"]);
    assert_eq!(rc_json, 0);
    let doc: Value = serde_json::from_str(&out_json).expect("valid status json");
    let stale = doc["stale"].as_array().expect("stale array");
    assert_eq!(stale.len(), 1, "doc={doc}");
    assert_eq!(stale[0]["prompt"], "prompts/config.prompt.md");
    assert_eq!(stale[0]["code"], "src/config.js");
    assert_eq!(stale[0]["direction"], "code-newer-than-prompt");
    assert_eq!(stale[0]["prompt_commit"], base_short);
    assert_eq!(stale[0]["code_commit"], head_short);

    // Explicit path filter scopes to the requested file only.
    let (rc_filt, out_filt, _) = run_pdd_bin(root, &["status", "--stale", "src/calc.js", "--json"]);
    assert_eq!(rc_filt, 0);
    let filt_doc: Value = serde_json::from_str(&out_filt).expect("valid status json");
    assert_eq!(filt_doc["stale_checked_pairs"], 1);
    assert_eq!(filt_doc["stale"].as_array().unwrap().len(), 0);

    // Offline `pdd lint` warns on src/config.js with code-newer-than-prompt and exits 0.
    let (rc_lint, out_lint, _) = run_pdd_bin(root, &["lint", "--json"]);
    assert_eq!(rc_lint, 0);
    let lint_doc: Value = serde_json::from_str(&out_lint).expect("valid lint json");
    let stale_findings: Vec<&Value> = lint_doc["findings"]
        .as_array()
        .expect("findings")
        .iter()
        .filter(|f| f["code"] == "prompt-code-stale")
        .collect();
    assert_eq!(stale_findings.len(), 1, "lint_doc={lint_doc}");
    assert_eq!(stale_findings[0]["severity"], "warn");
    assert_eq!(stale_findings[0]["path"], "src/config.js");
    assert!(
        stale_findings[0]["message"]
            .as_str()
            .unwrap_or("")
            .contains("code-newer-than-prompt"),
        "finding={}",
        stale_findings[0]
    );
}

#[test]
fn uncommitted_working_tree_edits_detect_drift_and_sync() {
    let (dir, _) = setup_bound_repo();
    let root = dir.path();
    let base_short = git(root, &["rev-parse", "--short=7", "HEAD"]);

    // 1. Dirty prompt only -> status --stale reports prompt-newer-than-code ("working-tree"),
    //    while offline `pdd lint --json` stays clean during uncommitted Prompt Space authoring.
    let (rc_lint_clean, out_lint_clean, _) = run_pdd_bin(root, &["lint", "--json"]);
    assert_eq!(rc_lint_clean, 0);
    write_file(
        root,
        "prompts/calc.prompt.md",
        "# Calculator\n\nAdds two integers (draft edit).\n\n## Dependencies\n\nNone.\n",
    );
    let (rc_lint_dirty, out_lint_dirty, _) = run_pdd_bin(root, &["lint", "--json"]);
    assert_eq!(rc_lint_dirty, 0);
    assert_eq!(
        out_lint_dirty, out_lint_clean,
        "uncommitted prompt prose edit must keep pdd lint --json identical"
    );
    let (rc1, out1, _) = run_pdd_bin(root, &["status", "--stale", "--json"]);
    assert_eq!(rc1, 0);
    let doc1: Value = serde_json::from_str(&out1).expect("valid json");
    assert_eq!(doc1["stale"].as_array().unwrap().len(), 1, "doc1={doc1}");
    assert_eq!(doc1["stale"][0]["direction"], "prompt-newer-than-code");
    assert_eq!(doc1["stale"][0]["prompt_commit"], "working-tree");
    assert_eq!(doc1["stale"][0]["code_commit"], base_short);

    // 2. Edit the bound code file too -> both dirty -> in sync (0 stale).
    write_file(
        root,
        "src/calc.js",
        "// Prompt: prompts/calc.prompt.md\n\nexport function add(a, b) { return Number(a) + Number(b); }\n",
    );
    let (rc2, out2, _) = run_pdd_bin(root, &["status", "--stale", "--json"]);
    assert_eq!(rc2, 0);
    let doc2: Value = serde_json::from_str(&out2).expect("valid json");
    assert_eq!(doc2["stale"].as_array().unwrap().len(), 0, "doc2={doc2}");

    // 3. Revert prompt only -> code dirty, prompt clean -> code-newer-than-prompt.
    git(root, &["checkout", "--", "prompts/calc.prompt.md"]);
    let (rc3, out3, _) = run_pdd_bin(root, &["status", "--stale", "--json"]);
    assert_eq!(rc3, 0);
    let doc3: Value = serde_json::from_str(&out3).expect("valid json");
    assert_eq!(doc3["stale"].as_array().unwrap().len(), 1, "doc3={doc3}");
    assert_eq!(doc3["stale"][0]["direction"], "code-newer-than-prompt");
    assert_eq!(doc3["stale"][0]["prompt_commit"], base_short);
    assert_eq!(doc3["stale"][0]["code_commit"], "working-tree");
}

#[test]
fn non_git_folder_and_unborn_head_fail_open_cleanly() {
    // 1. Plain non-Git folder.
    let non_git = tempdir().expect("tempdir");
    write_file(
        non_git.path(),
        "prompts/app.prompt.md",
        "# App\n\nGreets users.\n\n## Dependencies\n\nNone.\n",
    );
    write_file(
        non_git.path(),
        "src/app.js",
        "// Prompt: prompts/app.prompt.md\nexport const ok = true;\n",
    );

    let (rc_ng, out_ng, err_ng) = run_pdd_bin(non_git.path(), &["status", "--stale", "--json"]);
    assert_eq!(rc_ng, 0, "non-git status --stale must exit 0: err={err_ng}");
    let ng_doc: Value = serde_json::from_str(&out_ng).expect("valid json");
    assert_eq!(ng_doc["stale"].as_array().unwrap().len(), 0);
    assert_eq!(ng_doc["stale_checked_pairs"], 0);

    let (rc_ng_lint, out_ng_lint, err_ng_lint) = run_pdd_bin(non_git.path(), &["lint", "--json"]);
    assert_eq!(rc_ng_lint, 0, "out={out_ng_lint} err={err_ng_lint}");
    let ng_lint_doc: Value = serde_json::from_str(&out_ng_lint).expect("valid json");
    assert!(
        !ng_lint_doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "prompt-code-stale"),
        "non-git lint must emit 0 staleness findings: {ng_lint_doc}"
    );

    // 2. Git repo with unborn HEAD (0 commits yet).
    let unborn = tempdir().expect("tempdir");
    git(unborn.path(), &["init", "-q", "-b", "main"]);
    write_file(
        unborn.path(),
        "prompts/app.prompt.md",
        "# App\n\nGreets users.\n\n## Dependencies\n\nNone.\n",
    );
    write_file(
        unborn.path(),
        "src/app.js",
        "// Prompt: prompts/app.prompt.md\nexport const ok = true;\n",
    );

    let (rc_ub, out_ub, err_ub) = run_pdd_bin(unborn.path(), &["status", "--stale", "--json"]);
    assert_eq!(
        rc_ub, 0,
        "unborn HEAD status --stale must exit 0: err={err_ub}"
    );
    let ub_doc: Value = serde_json::from_str(&out_ub).expect("valid json");
    assert_eq!(ub_doc["stale"].as_array().unwrap().len(), 0);

    let (rc_ub_lint, out_ub_lint, err_ub_lint) = run_pdd_bin(unborn.path(), &["lint", "--json"]);
    assert_eq!(rc_ub_lint, 0, "out={out_ub_lint} err={err_ub_lint}");
    let ub_lint_doc: Value = serde_json::from_str(&out_ub_lint).expect("valid json");
    assert!(
        !ub_lint_doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "prompt-code-stale"),
        "unborn HEAD lint must emit 0 staleness findings: {ub_lint_doc}"
    );
}

#[test]
fn multi_file_prompt_avoids_false_positives_when_sibling_code_is_updated_with_prompt() {
    let dir = tempdir().expect("tempdir");
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);

    write_file(
        root,
        "prompts/multi.prompt.md",
        "# Multi\n\nOwns two sibling modules.\n\n## Dependencies\n\nNone.\n",
    );
    write_file(
        root,
        "src/a.js",
        "// Prompt: prompts/multi.prompt.md\nexport const a = 1;\n",
    );
    write_file(
        root,
        "src/b.js",
        "// Prompt: prompts/multi.prompt.md\nexport const b = 1;\n",
    );
    git(root, &["add", "."]);
    git(root, &["commit", "-q", "-m", "initial multi-file module"]);

    // Updating the prompt together with src/a.js leaves sibling src/b.js fresh (0 stale).
    write_file(
        root,
        "prompts/multi.prompt.md",
        "# Multi\n\nOwns two sibling modules (updated a).\n\n## Dependencies\n\nNone.\n",
    );
    write_file(
        root,
        "src/a.js",
        "// Prompt: prompts/multi.prompt.md\nexport const a = 2;\n",
    );
    git(root, &["add", "prompts/multi.prompt.md", "src/a.js"]);
    git(root, &["commit", "-q", "-m", "update prompt and src/a.js"]);

    let (rc1, out1, _) = run_pdd_bin(root, &["status", "--stale", "--json"]);
    assert_eq!(rc1, 0);
    let doc1: Value = serde_json::from_str(&out1).expect("valid json");
    assert_eq!(doc1["stale"].as_array().unwrap().len(), 0, "doc1={doc1}");

    // Updating the prompt ALONE (no owned code file updated) flags prompt-newer-than-code.
    write_file(
        root,
        "prompts/multi.prompt.md",
        "# Multi\n\nOwns two sibling modules (prompt-only edit).\n\n## Dependencies\n\nNone.\n",
    );
    git(root, &["add", "prompts/multi.prompt.md"]);
    git(root, &["commit", "-q", "-m", "prompt-only edit"]);

    let (rc2, out2, _) = run_pdd_bin(root, &["status", "--stale", "--json"]);
    assert_eq!(rc2, 0);
    let doc2: Value = serde_json::from_str(&out2).expect("valid json");
    let stale2 = doc2["stale"].as_array().unwrap();
    assert_eq!(stale2.len(), 2, "expected both owned files stale: {doc2}");
    assert!(stale2
        .iter()
        .all(|p| p["direction"] == "prompt-newer-than-code"));

    // Updating src/b.js alone (newer than prompt) flags src/b.js as code-newer-than-prompt.
    write_file(
        root,
        "src/b.js",
        "// Prompt: prompts/multi.prompt.md\nexport const b = 2;\n",
    );
    git(root, &["add", "src/b.js"]);
    git(root, &["commit", "-q", "-m", "update src/b.js alone"]);

    let (rc3, out3, _) = run_pdd_bin(root, &["status", "--stale", "--json"]);
    assert_eq!(rc3, 0);
    let doc3: Value = serde_json::from_str(&out3).expect("valid json");
    let stale3 = doc3["stale"].as_array().unwrap();
    assert_eq!(stale3.len(), 1, "doc3={doc3}");
    assert_eq!(stale3[0]["code"], "src/b.js");
    assert_eq!(stale3[0]["direction"], "code-newer-than-prompt");
}

#[test]
fn topo_order_handles_backdated_commit_timestamps_and_merge_edits() {
    let dir = tempdir().expect("tempdir");
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);

    write_file(
        root,
        "prompts/calc.prompt.md",
        "# Calculator\n\nAdds two integers.\n\n## Dependencies\n\nNone.\n",
    );
    write_file(
        root,
        "src/calc.js",
        "// Prompt: prompts/calc.prompt.md\nexport function add(a, b) { return a + b; }\n",
    );
    git(root, &["add", "."]);
    // Parent commit A has timestamp 2026-12-10T12:00:00Z.
    let out_a = Command::new("git")
        .args([
            "-c",
            "core.hooksPath=/dev/null",
            "commit",
            "-q",
            "-m",
            "parent commit A",
        ])
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", "Tester")
        .env("GIT_AUTHOR_EMAIL", "tester@example.com")
        .env("GIT_COMMITTER_NAME", "Tester")
        .env("GIT_COMMITTER_EMAIL", "tester@example.com")
        .env("GIT_AUTHOR_DATE", "2026-12-10T12:00:00Z")
        .env("GIT_COMMITTER_DATE", "2026-12-10T12:00:00Z")
        .output()
        .expect("commit A");
    assert!(out_a.status.success());
    let sha_a = git(root, &["rev-parse", "--short=7", "HEAD"]);

    // Child commit B modifies prompt ONLY, with a backdated timestamp 1 day EARLIER than A!
    write_file(
        root,
        "prompts/calc.prompt.md",
        "# Calculator\n\nAdds and subtracts two integers.\n\n## Dependencies\n\nNone.\n",
    );
    git(root, &["add", "prompts/calc.prompt.md"]);
    let out_b = Command::new("git")
        .args([
            "-c",
            "core.hooksPath=/dev/null",
            "commit",
            "-q",
            "-m",
            "backdated child commit B",
        ])
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", "Tester")
        .env("GIT_AUTHOR_EMAIL", "tester@example.com")
        .env("GIT_COMMITTER_NAME", "Tester")
        .env("GIT_COMMITTER_EMAIL", "tester@example.com")
        .env("GIT_AUTHOR_DATE", "2026-12-09T12:00:00Z")
        .env("GIT_COMMITTER_DATE", "2026-12-09T12:00:00Z")
        .output()
        .expect("commit B");
    assert!(out_b.status.success());
    let sha_b = git(root, &["rev-parse", "--short=7", "HEAD"]);

    // --topo-order must treat child commit B as newer than parent commit A despite clock skew!
    let (rc_status, out_status, _) = run_pdd_bin(root, &["status", "--stale", "--json"]);
    assert_eq!(rc_status, 0);
    let doc: Value = serde_json::from_str(&out_status).expect("valid status json");
    let stale = doc["stale"].as_array().expect("stale array");
    assert_eq!(stale.len(), 1, "doc={doc}");
    assert_eq!(stale[0]["direction"], "prompt-newer-than-code");
    assert_eq!(stale[0]["prompt_commit"], sha_b);
    assert_eq!(stale[0]["code_commit"], sha_a);

    let (rc_lint, out_lint, _) = run_pdd_bin(root, &["lint", "--json"]);
    assert_eq!(rc_lint, 0);
    let lint_doc: Value = serde_json::from_str(&out_lint).expect("valid lint json");
    let stale_findings: Vec<&Value> = lint_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "prompt-code-stale")
        .collect();
    assert_eq!(stale_findings.len(), 1, "lint_doc={lint_doc}");
    assert!(stale_findings[0]["message"]
        .as_str()
        .unwrap_or("")
        .contains("prompt-newer-than-code"));

    // Now create a merge commit that modifies src/calc.js ONLY inside the merge itself (conflict resolution / merge-only edit).
    git(root, &["checkout", "-q", "-b", "side"]);
    write_file(root, "README.md", "side branch note\n");
    git(root, &["add", "README.md"]);
    git(root, &["commit", "-q", "-m", "side branch readme"]);
    git(root, &["checkout", "-q", "main"]);
    git(root, &["merge", "-q", "--no-ff", "--no-commit", "side"]);
    write_file(
        root,
        "src/calc.js",
        "// Prompt: prompts/calc.prompt.md\nexport function add(a, b) { return a + b; }\nexport function sub(a, b) { return a - b; }\n",
    );
    git(root, &["add", "src/calc.js"]);
    git(
        root,
        &[
            "commit",
            "-q",
            "-m",
            "merge side with merge-only edit to calc.js",
        ],
    );
    let sha_merge = git(root, &["rev-parse", "--short=7", "HEAD"]);

    // Because `-c` reports merge-only edits, src/calc.js is now newer than prompts/calc.prompt.md!
    let (rc_merge, out_merge, _) = run_pdd_bin(root, &["status", "--stale", "--json"]);
    assert_eq!(rc_merge, 0);
    let merge_doc: Value = serde_json::from_str(&out_merge).expect("valid status json");
    let merge_stale = merge_doc["stale"].as_array().unwrap();
    assert_eq!(merge_stale.len(), 1, "merge_doc={merge_doc}");
    assert_eq!(merge_stale[0]["direction"], "code-newer-than-prompt");
    assert_eq!(merge_stale[0]["code_commit"], sha_merge);
    assert_eq!(merge_stale[0]["prompt_commit"], sha_b);
}

#[test]
fn uncommitted_bindings_or_header_edits_never_spoil_committed_lint_staleness() {
    let (dir, _bindings_v1) = setup_bound_repo();
    let root = dir.path();

    // Commit an unbound file first, then commit a prompt-only edit to prompts/calc.prompt.md
    // so HEAD has:
    //   - (prompts/calc.prompt.md, src/calc.js) -> committed stale (prompt-newer-than-code)
    //   - src/unbound.js -> NOT bound in HEAD, committed earlier than prompts/calc.prompt.md
    write_file(root, "src/unbound.js", "export const x = 1;\n");
    git(root, &["add", "src/unbound.js"]);
    git(root, &["commit", "-q", "-m", "add unbound.js"]);

    write_file(
        root,
        "prompts/calc.prompt.md",
        "# Calculator\n\nAdds and subtracts two integers.\n\n## Dependencies\n\nNone.\n",
    );
    git(root, &["add", "prompts/calc.prompt.md"]);
    git(root, &["commit", "-q", "-m", "prompt-only edit to calc"]);

    // Baseline committed-history lint sees ONLY src/calc.js stale (1 finding).
    let (rc0, out0, _) = run_pdd_bin(root, &["lint", "--json"]);
    assert_eq!(rc0, 0);
    let doc0: Value = serde_json::from_str(&out0).expect("json");
    let stale0: Vec<&Value> = doc0["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "prompt-code-stale")
        .collect();
    assert_eq!(stale0.len(), 1, "doc0={doc0}");
    assert_eq!(stale0[0]["path"], "src/calc.js");

    // 1. Uncommitted working-tree edit to `pdd-bindings.json` binding `src/unbound.js` to
    //    `prompts/calc.prompt.md` must NOT spuriously add a committed-history warning in `pdd lint`.
    write_file(
        root,
        "pdd-bindings.json",
        r#"{
  "schema_version": "pdd.bindings.v1",
  "modules": [
    { "module": "src/config.js", "prompt": "prompts/config.prompt.md" },
    { "module": "src/unbound.js", "prompt": "prompts/calc.prompt.md" }
  ]
}
"#,
    );
    // 2. Uncommitted working-tree edit removing `// Prompt:` header from `src/calc.js` must NOT
    //    spuriously suppress the committed-history warning for `src/calc.js` in `pdd lint`.
    write_file(
        root,
        "src/calc.js",
        "export function add(a, b) { return a + b; }\n",
    );

    let (rc1, out1, _) = run_pdd_bin(root, &["lint", "--json"]);
    assert_eq!(rc1, 0);
    let doc1: Value = serde_json::from_str(&out1).expect("json");
    let stale1: Vec<&Value> = doc1["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "prompt-code-stale")
        .collect();
    assert_eq!(
        stale1.len(),
        1,
        "uncommitted bindings/header edits must not add or suppress committed-history lint warnings: {doc1}"
    );
    assert_eq!(stale1[0]["path"], "src/calc.js");
}

#[test]
fn ours_merge_ignores_discarded_side_branch_edits() {
    let dir = tempdir().expect("tempdir");
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);

    write_file(
        root,
        "prompts/calc.prompt.md",
        "# Calculator\n\nAdds two integers.\n\n## Dependencies\n\nNone.\n",
    );
    write_file(
        root,
        "src/calc.js",
        "// Prompt: prompts/calc.prompt.md\nexport function add(a, b) { return a + b; }\n",
    );
    git(root, &["add", "."]);
    git(root, &["commit", "-q", "-m", "base bound commit"]);
    let sha_base = git(root, &["rev-parse", "--short=7", "HEAD"]);

    // Side branch modifies src/calc.js (later discarded by `-s ours`).
    git(root, &["checkout", "-q", "-b", "side"]);
    write_file(
        root,
        "src/calc.js",
        "// Prompt: prompts/calc.prompt.md\nexport function add(a, b) { return a + b + 1; }\n",
    );
    git(root, &["add", "src/calc.js"]);
    git(
        root,
        &["commit", "-q", "-m", "side edits calc.js (to be discarded)"],
    );

    // Mainline updates prompts/calc.prompt.md only, then merges `side` with `-s ours`
    // keeping mainline's older src/calc.js verbatim.
    git(root, &["checkout", "-q", "main"]);
    write_file(
        root,
        "prompts/calc.prompt.md",
        "# Calculator\n\nAdds and multiplies two integers.\n\n## Dependencies\n\nNone.\n",
    );
    git(root, &["add", "prompts/calc.prompt.md"]);
    git(root, &["commit", "-q", "-m", "main edits prompt only"]);
    let sha_main_prompt = git(root, &["rev-parse", "--short=7", "HEAD"]);

    git(
        root,
        &[
            "merge",
            "-q",
            "-s",
            "ours",
            "side",
            "-m",
            "merge side -s ours",
        ],
    );

    // Because `-s ours` discarded side's calc.js edit, prompts/calc.prompt.md (sha_main_prompt)
    // is STILL newer than src/calc.js (sha_base) -> prompt-newer-than-code!
    let (rc_status, out_status, _) = run_pdd_bin(root, &["status", "--stale", "--json"]);
    assert_eq!(rc_status, 0);
    let doc: Value = serde_json::from_str(&out_status).expect("valid status json");
    let stale = doc["stale"].as_array().expect("stale array");
    assert_eq!(stale.len(), 1, "doc={doc}");
    assert_eq!(stale[0]["direction"], "prompt-newer-than-code");
    assert_eq!(stale[0]["prompt_commit"], sha_main_prompt);
    assert_eq!(stale[0]["code_commit"], sha_base);

    let (rc_lint, out_lint, _) = run_pdd_bin(root, &["lint", "--json"]);
    assert_eq!(rc_lint, 0);
    let lint_doc: Value = serde_json::from_str(&out_lint).expect("valid lint json");
    let stale_findings: Vec<&Value> = lint_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "prompt-code-stale")
        .collect();
    assert_eq!(stale_findings.len(), 1, "lint_doc={lint_doc}");
    assert!(stale_findings[0]["message"]
        .as_str()
        .unwrap_or("")
        .contains("prompt-newer-than-code"));
}

#[test]
fn yaml_and_toml_files_with_prompt_headers_are_checked_for_staleness() {
    let dir = tempdir().expect("tempdir");
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);

    write_file(
        root,
        "prompts/cfg.prompt.md",
        "# Service Config\n\nDefines default timeout and port settings.\n\n## Dependencies\n\nNone.\n",
    );
    write_file(
        root,
        "config/service.yaml",
        "# Prompt: prompts/cfg.prompt.md\nport: 8080\ntimeout_ms: 5000\n",
    );
    write_file(
        root,
        "config/service.toml",
        "# Prompt: prompts/cfg.prompt.md\nport = 8080\ntimeout_ms = 5000\n",
    );
    git(root, &["add", "."]);
    git(
        root,
        &["commit", "-q", "-m", "initial yaml and toml config"],
    );

    // Update service.yaml only without updating prompts/cfg.prompt.md -> code-newer-than-prompt!
    write_file(
        root,
        "config/service.yaml",
        "# Prompt: prompts/cfg.prompt.md\nport: 9090\ntimeout_ms: 5000\n",
    );
    git(root, &["add", "config/service.yaml"]);
    git(root, &["commit", "-q", "-m", "change yaml port only"]);

    let (rc_status, out_status, _) = run_pdd_bin(root, &["status", "--stale", "--json"]);
    assert_eq!(rc_status, 0);
    let doc: Value = serde_json::from_str(&out_status).expect("valid status json");
    assert_eq!(
        doc["stale_checked_pairs"], 2,
        "both yaml and toml must be discovered: {doc}"
    );
    let stale = doc["stale"].as_array().expect("stale array");
    assert_eq!(stale.len(), 1, "doc={doc}");
    assert_eq!(stale[0]["prompt"], "prompts/cfg.prompt.md");
    assert_eq!(stale[0]["code"], "config/service.yaml");
    assert_eq!(stale[0]["direction"], "code-newer-than-prompt");

    let (rc_lint, out_lint, _) = run_pdd_bin(root, &["lint", "--json"]);
    assert_eq!(rc_lint, 0);
    let lint_doc: Value = serde_json::from_str(&out_lint).expect("valid lint json");
    let stale_findings: Vec<&Value> = lint_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "prompt-code-stale")
        .collect();
    assert_eq!(stale_findings.len(), 1, "lint_doc={lint_doc}");
    assert_eq!(stale_findings[0]["path"], "config/service.yaml");
    assert!(stale_findings[0]["message"]
        .as_str()
        .unwrap_or("")
        .contains("code-newer-than-prompt"));
}

#[test]
fn stale_flag_rejects_conflicting_status_modes() {
    let (dir, _) = setup_bound_repo();
    let root = dir.path();

    for argv in [
        &["status", "--stale", "--check"][..],
        &["status", "--stale", "--files"][..],
        &["status", "--stale", "--changed"][..],
    ] {
        let (code, _out, err) = run_pdd_bin(root, argv);
        assert_eq!(
            code, 2,
            "expected exit 2 for conflicting flags {:?}, stderr={err}",
            argv
        );
        assert!(
            err.contains("Cannot combine --stale"),
            "expected clear conflict error for {:?}, got: {err}",
            argv
        );
    }
}
