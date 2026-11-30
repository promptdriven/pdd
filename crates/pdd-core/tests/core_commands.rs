use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[cfg(unix)]
use std::os::unix::fs::symlink;

use serde_json::Value;
use tempfile::TempDir;

use pdd_core::core::diff_symbols::extract_diff_summary;

fn pdd_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_pdd-core"))
}

fn run_git(cwd: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(cwd)
        .env("GIT_AUTHOR_NAME", "Test")
        .env("GIT_AUTHOR_EMAIL", "test@example.com")
        .env("GIT_COMMITTER_NAME", "Test")
        .env("GIT_COMMITTER_EMAIL", "test@example.com")
        .output()
        .expect("git command failed");
    assert!(
        out.status.success(),
        "git {args:?} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn init_git_repo() -> TempDir {
    let dir = TempDir::new().unwrap();
    run_git(dir.path(), &["init", "-b", "main"]);
    run_git(dir.path(), &["config", "user.name", "Test"]);
    run_git(dir.path(), &["config", "user.email", "test@example.com"]);
    dir
}

fn write_file(root: &Path, rel: &str, content: &str) {
    let full = root.join(rel);
    if let Some(p) = full.parent() {
        fs::create_dir_all(p).unwrap();
    }
    fs::write(full, content).unwrap();
}

fn run_pdd(cwd: &Path, args: &[&str]) -> std::process::Output {
    Command::new(pdd_bin())
        .args(args)
        .current_dir(cwd)
        .output()
        .expect("pdd-core invocation failed")
}

#[test]
fn status_real_repo_symlinks_changed_branch_widening_and_errors() {
    let repo = init_git_repo();
    let root = repo.path();
    let root_canon = fs::canonicalize(root)
        .unwrap()
        .to_string_lossy()
        .to_string();

    write_file(
        root,
        "AGENTS.md",
        "<!-- pdd:start -->\nUse PDD.\n<!-- pdd:end -->\n",
    );
    #[cfg(unix)]
    symlink("AGENTS.md", root.join("CLAUDE.md")).unwrap();
    #[cfg(not(unix))]
    write_file(
        root,
        "CLAUDE.md",
        "<!-- pdd:start -->\nUse PDD.\n<!-- pdd:end -->\n",
    );

    write_file(
        root,
        "prompts/pay.prompt.md",
        "# Pay\n\nOwn `src/pay.rs`.\n",
    );
    write_file(root, "prompts/tax.prompt.md", "# Tax\n");
    write_file(
        root,
        "user_stories/pay.md",
        "# Pay\n\n## Acceptance criteria\n\n1. Prints \"ok\".\n",
    );
    write_file(
        root,
        "test/runtime/pay.json",
        r#"{"entry_path":"prompts/pay.prompt.md","steps":[{"id":"s1","op":"pay","input":{}}]}"#,
    );
    write_file(
        root,
        "pdd.json",
        r#"{"verify":{"test":"cargo test","paths":[{"id":"payments","name":"Payment flow","when":["src/pay.rs"],"run":"cargo test --test payments"}]}}"#,
    );
    write_file(
        root,
        "src/pay.rs",
        "// Prompt: prompts/pay.prompt.md\n\npub fn pay() -> i64 { 1 }\n",
    );
    run_git(root, &["add", "."]);
    run_git(root, &["commit", "-m", "initial"]);

    // AC1: status --json with in-repo CLAUDE.md -> AGENTS.md symlink, verify.paths omits "run"
    let out_json = run_pdd(root, &["status", "--json"]);
    assert_eq!(out_json.status.code(), Some(0));
    let v: Value = serde_json::from_slice(&out_json.stdout).unwrap();
    assert_eq!(v["schema_version"], "pdd.status.v1");
    assert_eq!(v["root"], root_canon);
    assert!(v.get("repo").is_none());
    assert_eq!(v["instruction_file"], "CLAUDE.md");
    assert_eq!(v["has_pdd_block"], true);
    assert_eq!(v["counts"]["prompts"], 2);
    assert_eq!(v["counts"]["stories"], 1);
    assert_eq!(v["counts"]["tests"], 1);
    assert_eq!(v["counts"]["orphans"], 0);
    assert_eq!(v["counts"]["verify_paths"], 1);
    assert!(v["verify"]["paths"][0].get("run").is_none());

    // AC2: human summary <= 12 lines
    let out_human = run_pdd(root, &["status"]);
    assert_eq!(out_human.status.code(), Some(0));
    let human_str = String::from_utf8_lossy(&out_human.stdout);
    assert!(human_str.lines().count() <= 12);
    assert!(human_str.contains("PDD status: 2 prompts, 1 Story, 1 test"));
    assert!(human_str.contains("Repo init: ready (CLAUDE.md)"));

    // AC3: branch-diff widening on clean committed branch ahead of main
    run_git(root, &["checkout", "-b", "feat-pay"]);
    write_file(
        root,
        "src/pay.rs",
        "// Prompt: prompts/pay.prompt.md\n\npub fn pay() -> i64 { 2 }\n",
    );
    run_git(root, &["add", "src/pay.rs"]);
    run_git(root, &["commit", "-m", "update pay"]);

    let out_changed = run_pdd(root, &["status", "--changed", "--json"]);
    assert_eq!(out_changed.status.code(), Some(0));
    let vc: Value = serde_json::from_slice(&out_changed.stdout).unwrap();
    assert_eq!(vc["changed"], serde_json::json!(["src/pay.rs"]));
    assert_eq!(vc["files"][0]["path"], "src/pay.rs");
    assert_eq!(vc["files"][0]["owner"], "prompts/pay.prompt.md");
    assert_eq!(vc["files"][0]["source"], "header");
    assert_eq!(vc["verify"]["matched"], serde_json::json!(["payments"]));

    // AC5: escaping path exits 2 with exact diagnostic
    let out_esc = run_pdd(root, &["status", "../outside.rs"]);
    assert_eq!(out_esc.status.code(), Some(2));
    assert_eq!(
        String::from_utf8_lossy(&out_esc.stderr),
        "../outside.rs is not a file path inside this repository.\n"
    );

    // Escaping CLAUDE.md symlink MUST NOT report ready
    #[cfg(unix)]
    {
        let outside = TempDir::new().unwrap();
        let outside_file = outside.path().join("evil.md");
        fs::write(&outside_file, "<!-- pdd:start -->\nx\n<!-- pdd:end -->\n").unwrap();
        fs::remove_file(root.join("CLAUDE.md")).unwrap();
        symlink(&outside_file, root.join("CLAUDE.md")).unwrap();
        let out_evil = run_pdd(root, &["status", "--json"]);
        assert_eq!(out_evil.status.code(), Some(0));
        let ve: Value = serde_json::from_slice(&out_evil.stdout).unwrap();
        assert_eq!(ve["instruction_file"], "CLAUDE.md");
        assert_eq!(ve["has_pdd_block"], false);
    }
}

#[test]
fn owner_real_repo_precedence_fences_truncation_oversized_bindings_and_misplaced_test() {
    let repo = init_git_repo();
    let root = repo.path();

    write_file(root, "prompts/pay.prompt.md", "# Pay\n");
    write_file(root, "prompts/pay-extra.prompt.md", "# Pay extra\n");
    write_file(
        root,
        "prompts/tax.prompt.md",
        "# Tax\n\nOwn `src/tax.rs`.\n",
    );
    write_file(root, "prompts/tests/pay.prompt.md", "# Bad test prompt\n");
    write_file(
        root,
        "pdd-bindings.json",
        r#"{"schema_version":"pdd.bindings.v1","modules":[{"module":"src/pay.rs","prompt":"prompts/pay.prompt.md"}]}"#,
    );
    write_file(
        root,
        "src/pay.rs",
        "// Prompt: prompts/pay-extra.prompt.md\n\npub const PAY: i32 = 1;\n",
    );
    write_file(root, "src/tax.rs", "pub fn tax(n: i64) -> i64 { n }\n");
    write_file(
        root,
        "src/missing.rs",
        "// Prompt: prompts/gone.prompt.md\n\npub fn m() {}\n",
    );
    // Nested fence where inner ``` must not close outer ````
    write_file(
        root,
        "docs/guide.md",
        "# Guide\n\n````markdown\n```\n// Prompt: prompts/pay.prompt.md\n```\n````\n",
    );
    // > 4,096 byte file where header is cut across byte 4,096
    let padded = format!("{}\n// Prompt: prompts/pay.prompt.md\n", "a".repeat(4_085));
    write_file(root, "src/cut_head.rs", &padded);
    // Test file owned by ordinary prod prompt -> warning + exit 0
    write_file(
        root,
        "tests/pay_test.rs",
        "// Prompt: prompts/pay.prompt.md\n#[test] fn t() {}\n",
    );

    run_git(root, &["add", "."]);
    run_git(root, &["commit", "-m", "owner fixture"]);

    // AC1: binding > header precedence
    let out1 = run_pdd(root, &["owner", "src/pay.rs", "--json"]);
    assert_eq!(out1.status.code(), Some(0));
    let v1: Value = serde_json::from_slice(&out1.stdout).unwrap();
    assert_eq!(v1["schema_version"], "pdd.owner.v1");
    assert_eq!(v1["files"][0]["owner"], "prompts/pay.prompt.md");
    assert_eq!(
        v1["files"][0]["owners"],
        serde_json::json!(["prompts/pay.prompt.md", "prompts/pay-extra.prompt.md"])
    );
    assert_eq!(v1["files"][0]["source"], "binding");
    assert_eq!(v1["files"][0]["certain"], true);

    // AC2: nested fenced code block ignored
    let out2 = run_pdd(root, &["owner", "docs/guide.md", "--json"]);
    assert_eq!(out2.status.code(), Some(0));
    let v2: Value = serde_json::from_slice(&out2.stdout).unwrap();
    assert_eq!(v2["files"][0]["owner"], Value::Null);
    assert_eq!(v2["files"][0]["certain"], true);

    // > 4,096-byte head truncation drops cut final line
    let out_cut = run_pdd(root, &["owner", "src/cut_head.rs", "--json"]);
    assert_eq!(out_cut.status.code(), Some(0));
    let v_cut: Value = serde_json::from_slice(&out_cut.stdout).unwrap();
    assert_eq!(v_cut["files"][0]["owner"], Value::Null);

    // AC3: prose hint advisory-only
    let out3 = run_pdd(root, &["owner", "src/tax.rs", "--json"]);
    assert_eq!(out3.status.code(), Some(0));
    let v3: Value = serde_json::from_slice(&out3.stdout).unwrap();
    assert_eq!(v3["files"][0]["owner"], Value::Null);
    assert_eq!(v3["files"][0]["certain"], true);
    assert!(v3["files"][0]["note"]
        .as_str()
        .unwrap()
        .contains("prompts/tax.prompt.md"));

    // AC4: missing prompt sets certain=false
    let out4 = run_pdd(root, &["owner", "src/missing.rs", "--json"]);
    assert_eq!(out4.status.code(), Some(0));
    let v4: Value = serde_json::from_slice(&out4.stdout).unwrap();
    assert_eq!(v4["files"][0]["certain"], false);
    assert!(v4["files"][0]["note"]
        .as_str()
        .unwrap()
        .contains("prompts/gone.prompt.md"));

    // AC5: misplaced test prompt exits 1; escaping path exits 2; prod prompt on test file warns + exits 0
    let out5a = run_pdd(root, &["owner", "prompts/tests/pay.prompt.md"]);
    assert_eq!(out5a.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out5a.stderr).contains("Error: misplaced test prompt:"));

    let out5b = run_pdd(root, &["owner", "../outside.rs"]);
    assert_eq!(out5b.status.code(), Some(2));
    assert_eq!(
        String::from_utf8_lossy(&out5b.stderr),
        "../outside.rs is not a file path inside this repository.\n"
    );

    let out_warn = run_pdd(root, &["owner", "tests/pay_test.rs"]);
    assert_eq!(out_warn.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&out_warn.stderr).contains("Warning: misplaced prompt owner:"));

    // Oversized (> 64 KiB) pdd-bindings.json fails closed (certain: false)
    write_file(
        root,
        "pdd-bindings.json",
        &format!(
            "{{\"schema_version\":\"pdd.bindings.v1\",\"pad\":\"{}\",\"modules\":[]}}",
            "x".repeat(70_000)
        ),
    );
    let out_big = run_pdd(root, &["owner", "src/tax.rs", "--json"]);
    assert_eq!(out_big.status.code(), Some(0));
    let v_big: Value = serde_json::from_slice(&out_big.stdout).unwrap();
    assert_eq!(v_big["files"][0]["certain"], false);
}

#[test]
fn files_real_repo_closure_native_only_and_unreadable_isolation() {
    let repo = init_git_repo();
    let root = repo.path();

    write_file(
        root,
        "prompts/host.prompt.md",
        "---\nkind: native-only\nreason: OS socket\n---\n# Host\n",
    );
    write_file(
        root,
        "prompts/ledger.prompt.md",
        "# Ledger\n\n## Dependencies\n\n- [Tax](tax.prompt.md)\n",
    );
    write_file(root, "prompts/tax.prompt.md", "# Tax\n");
    write_file(
        root,
        "user_stories/ledger.md",
        "# Ledger\n\n## Acceptance criteria\n\n1. Returns \"ok\".\n",
    );
    write_file(
        root,
        "test/runtime/ledger.json",
        r#"{"entry_path":"prompts/ledger.prompt.md","steps":[{"id":"s1","op":"run","input":{}}]}"#,
    );
    write_file(
        root,
        "test/runtime/stray.json",
        r#"{"story_path":"user_stories/stray.md","steps":[]}"#,
    );
    write_file(
        root,
        "prompts/secret_unreadable.prompt.md",
        "TOP_SECRET_BODY_DO_NOT_LEAK\n",
    );

    run_git(root, &["add", "."]);
    run_git(root, &["commit", "-m", "files fixture"]);

    // Make one prompt unreadable via symlink (works even under root in containers where chmod 000 might be readable)
    #[cfg(unix)]
    {
        fs::remove_file(root.join("prompts/secret_unreadable.prompt.md")).unwrap();
        symlink(
            "prompts/tax.prompt.md",
            root.join("prompts/secret_unreadable.prompt.md"),
        )
        .unwrap();
    }

    // AC1, AC3, AC4: JSON output deterministic, zero absolute paths, transitive closure, isolated refusal
    let out_json = run_pdd(root, &["files", "--json"]);
    assert_eq!(out_json.status.code(), Some(0));
    let stdout_str = String::from_utf8_lossy(&out_json.stdout);
    assert!(!stdout_str.contains("TOP_SECRET_BODY_DO_NOT_LEAK"));
    assert!(!stdout_str.contains(&root.to_string_lossy().to_string()));
    let v: Value = serde_json::from_str(&stdout_str).unwrap();
    assert_eq!(v["schema_version"], "pdd.files.v1");
    assert_eq!(v["orphans"].as_array().unwrap().len(), 1);
    assert_eq!(
        v["tests"][0]["prompts"],
        serde_json::json!(["prompts/ledger.prompt.md", "prompts/tax.prompt.md"])
    );
    let prompts = v["prompts"].as_array().unwrap();
    let host = prompts
        .iter()
        .find(|p| p["path"] == "prompts/host.prompt.md")
        .unwrap();
    let ledger = prompts
        .iter()
        .find(|p| p["path"] == "prompts/ledger.prompt.md")
        .unwrap();
    assert_eq!(host["native_only"], true);
    assert_eq!(ledger["native_only"], false);
    #[cfg(unix)]
    {
        let unr = prompts
            .iter()
            .find(|p| p["path"] == "prompts/secret_unreadable.prompt.md")
            .unwrap();
        assert_eq!(unr["has_interface"], Value::Null);
        assert!(v["refusals"]
            .as_array()
            .unwrap()
            .iter()
            .any(|r| r["code"] == "source-unreadable"));
    }

    // AC2: human output
    let out_txt = run_pdd(root, &["files"]);
    assert_eq!(out_txt.status.code(), Some(0));
    let txt = String::from_utf8_lossy(&out_txt.stdout);
    assert!(txt.contains("Prompt: prompts/host.prompt.md (native-only)"));
    assert!(txt.contains("Story: user_stories/ledger.md; tests: test/runtime/ledger.json"));
    assert!(txt.contains("Test: test/runtime/ledger.json; Stories: user_stories/ledger.md; prompts: prompts/ledger.prompt.md"));
}

#[test]
fn update_real_repo_polyglot_symbols_advisory_stale_deleted_and_readonly() {
    // AC1: polyglot diff symbols across Rust, JS/TS, Python, Go
    let poly_diff = "\
--- a/multi\n+++ b/multi\n\
-pub fn old_tax() {}\n\
+pub fn compute_tax(cents: i64) -> i64 {\n\
+    cents\n\
+export async function fetchOrder() {}\n\
-def remove_me():\n\
+def keep_or_update():\n\
-def keep_or_update():\n\
+func (s *Svc) HandleGo() {}\n";
    let sum = extract_diff_summary(poly_diff);
    assert_eq!(sum.added, 5);
    assert_eq!(sum.removed, 3);
    let sym_map: std::collections::BTreeMap<_, _> = sum
        .changed_symbols
        .iter()
        .map(|s| (s.symbol.as_str(), s.kind.as_str()))
        .collect();
    assert_eq!(sym_map.get("compute_tax"), Some(&"added"));
    assert_eq!(sym_map.get("old_tax"), Some(&"removed"));
    assert_eq!(sym_map.get("fetchOrder"), Some(&"added"));
    assert_eq!(sym_map.get("remove_me"), Some(&"removed"));
    assert_eq!(sym_map.get("keep_or_update"), Some(&"updated"));
    assert_eq!(sym_map.get("HandleGo"), Some(&"added"));

    // Real repo for AC2, AC3, AC4, AC5
    let repo = init_git_repo();
    let root = repo.path();

    write_file(root, "prompts/pay.prompt.md", "# Pay\n");
    write_file(root, "prompts/legacy.prompt.md", "# Legacy\n");
    write_file(
        root,
        "src/pay.rs",
        "// Prompt: prompts/pay.prompt.md\n\npub fn pay() -> i64 { 1 }\n",
    );
    write_file(
        root,
        "src/legacy.rs",
        "// Generated from prompts/legacy.prompt.md (sha256: 0000000000000000000000000000000000000000000000000000000000000000).\npub fn legacy() -> i64 { 1 }\n",
    );
    write_file(root, "tests/pay_test.rs", "#[test] fn t() {}\n");
    write_file(root, "docs/guide.md", "# Guide\n");
    write_file(root, ".github/workflows/ci.yml", "name: ci\n");
    run_git(root, &["add", "."]);
    run_git(root, &["commit", "-m", "base"]);

    // Modify pay.rs (hashless), non-product files, and add unowned src/new_helper.rs
    write_file(
        root,
        "src/pay.rs",
        "// Prompt: prompts/pay.prompt.md\n\npub fn pay() -> i64 { 2 }\n",
    );
    write_file(root, "tests/pay_test.rs", "#[test] fn t2() {}\n");
    write_file(root, "docs/guide.md", "# Guide v2\n");
    write_file(root, ".github/workflows/ci.yml", "name: ci-2\n");
    write_file(root, "src/new_helper.rs", "pub fn helper() -> i64 { 1 }\n");

    // AC2 & AC4: hashless changed -> advisory reminder, exit 0; non-product excluded from unowned
    let out_adv = run_pdd(root, &["update", "--check", "--json"]);
    assert_eq!(out_adv.status.code(), Some(0));
    let v_adv: Value = serde_json::from_slice(&out_adv.stdout).unwrap();
    assert_eq!(v_adv["schema_version"], "pdd.update-sync.v1");
    assert_eq!(v_adv["ok"], true);
    assert_eq!(v_adv["drifted"], serde_json::json!([]));
    assert_eq!(v_adv["updated"], serde_json::json!([]));
    assert_eq!(v_adv["reminders"].as_array().unwrap().len(), 1);
    assert_eq!(v_adv["reminders"][0]["path"], "src/pay.rs");
    assert_eq!(v_adv["unowned"].as_array().unwrap().len(), 1);
    assert_eq!(v_adv["unowned"][0]["path"], "src/new_helper.rs");
    // Unchanged state check: strictly read-only, zero .pdd/sync created
    assert!(!root.join(".pdd").exists());

    // AC3: stale legacy sha256 fails --check with exit 1
    write_file(
        root,
        "src/legacy.rs",
        "// Generated from prompts/legacy.prompt.md (sha256: 0000000000000000000000000000000000000000000000000000000000000000).\npub fn legacy() -> i64 { 2 }\n",
    );
    let out_stale = run_pdd(root, &["update", "--check", "--json"]);
    assert_eq!(out_stale.status.code(), Some(1));
    let v_stale: Value = serde_json::from_slice(&out_stale.stdout).unwrap();
    assert_eq!(v_stale["ok"], false);
    assert_eq!(v_stale["updated"], serde_json::json!([]));
    assert!(v_stale["drifted"]
        .as_array()
        .unwrap()
        .iter()
        .any(|d| d["status"] == "prompt-stale"));

    // AC5: --write refused with exit 2 and 0 writes
    let out_w = run_pdd(root, &["update", "--write"]);
    assert_eq!(out_w.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out_w.stderr).contains("Location: pdd update --write"));
    assert!(!root.join(".pdd").exists());

    // Deleted bound module fails `update --all --check` with exit 1 (`drifted` status `deleted`)
    write_file(
        root,
        "pdd-bindings.json",
        r#"{"schema_version":"pdd.bindings.v1","modules":[{"module":"src/gone_bound.rs","prompt":"prompts/pay.prompt.md"}]}"#,
    );
    let out_del = run_pdd(root, &["update", "--all", "--check", "--json"]);
    assert_eq!(out_del.status.code(), Some(1));
    let v_del: Value = serde_json::from_slice(&out_del.stdout).unwrap();
    assert!(v_del["drifted"]
        .as_array()
        .unwrap()
        .iter()
        .any(|d| d["path"] == "src/gone_bound.rs" && d["status"] == "deleted"));

    // Oversized (> 64 KiB) pdd-bindings.json fails closed with exit 2 in `update`
    write_file(
        root,
        "pdd-bindings.json",
        &format!(
            "{{\"schema_version\":\"pdd.bindings.v1\",\"pad\":\"{}\",\"modules\":[]}}",
            "x".repeat(70_000)
        ),
    );
    let out_big_u = run_pdd(root, &["update", "--check"]);
    assert_eq!(out_big_u.status.code(), Some(2));
}
