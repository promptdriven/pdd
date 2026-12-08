//! Ports of the JS `pdd status --changed/--check` and `pdd owner` tests
//! (test/update-sync*.test.mjs, test/file-owner.test.mjs) to the Rust CLI, plus the
//! binary-level parts of the scenario/discovery and prove ports.
//! Each test drives the real `pdd` binary in a temp Git repo with a temp HOME,
//! or calls the public `pdd_core` API for pure helpers.
#![allow(dead_code, unused_imports)]

use pdd_core::ownership::changed_map::reminder_for_module;
use pdd_core::ownership::git_diff::extract_diff_summary;
use pdd_core::ownership::{
    find_owners, find_test_prompt_violations, header_entries, header_hash_state, header_prompts,
    is_test_owned_path, is_test_prompt_path, module_content_hash, prompt_claims,
    prompt_header_hash, update_header_hash,
};
use pdd_infra::glob_regex::sha256_hex;
use serde_json::{json, Value};
use std::fs;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::TempDir;

const HEX: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";

struct Repo {
    dir: TempDir,
    home: TempDir,
}

impl Repo {
    fn new(files: &[(&str, &str)]) -> Repo {
        let repo = Repo {
            dir: tempfile::tempdir().unwrap(),
            home: tempfile::tempdir().unwrap(),
        };
        repo.git(&["init", "-q", "-b", "main"]);
        for (rel, text) in files {
            repo.write(rel, text);
        }
        if !files.is_empty() {
            repo.commit("init");
        }
        repo
    }

    fn root(&self) -> PathBuf {
        fs::canonicalize(self.dir.path()).unwrap()
    }

    fn path(&self, rel: &str) -> PathBuf {
        self.root().join(rel)
    }

    fn write(&self, rel: &str, text: &str) {
        let full = self.path(rel);
        fs::create_dir_all(full.parent().unwrap()).unwrap();
        fs::write(full, text).unwrap();
    }

    fn rm(&self, rel: &str) {
        fs::remove_file(self.path(rel)).unwrap();
    }

    fn link(&self, target: &str, rel: &str) {
        symlink(self.path(target), self.path(rel)).unwrap();
    }

    fn git(&self, args: &[&str]) -> String {
        let out = Command::new("git")
            .args(["-c", "commit.gpgsign=false"])
            .args(args)
            .current_dir(self.dir.path())
            .env("HOME", self.home.path())
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("GIT_AUTHOR_NAME", "Test")
            .env("GIT_AUTHOR_EMAIL", "test@example.invalid")
            .env("GIT_COMMITTER_NAME", "Test")
            .env("GIT_COMMITTER_EMAIL", "test@example.invalid")
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "git {args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    }

    fn commit(&self, msg: &str) {
        self.git(&["add", "-A"]);
        self.git(&["commit", "-qm", msg]);
    }

    fn pdd_in(&self, cwd: &Path, args: &[&str]) -> (i32, String, String) {
        let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(args)
            .current_dir(cwd)
            .env("HOME", self.home.path())
            .env("PDD_STATE_DIR", self.home.path().join("state"))
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env("PDD_RUNTIME_URL", "invalid")
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .output()
            .unwrap();
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }

    fn pdd(&self, args: &[&str]) -> (i32, String, String) {
        self.pdd_in(&self.root(), args)
    }

    fn code(&self, args: &[&str]) -> i32 {
        self.pdd(args).0
    }

    /// Runs `pdd <args>`, asserts the exit code, and returns the `changed_map` object.
    fn map(&self, args: &[&str], want: i32) -> Value {
        let (code, out, err) = self.pdd(args);
        assert_eq!(code, want, "pdd {args:?}\nstdout: {out}\nstderr: {err}");
        let doc: Value = serde_json::from_str(&out).unwrap_or_else(|e| panic!("{e}: {out}"));
        assert_eq!(doc["schema_version"], "pdd.status.v1");
        assert_eq!(doc["changed_map"]["schema_version"], "pdd.changed-map.v1");
        doc["changed_map"].clone()
    }
}

fn bindings(modules: &[(&str, &str)]) -> String {
    let rows: Vec<Value> = modules
        .iter()
        .map(|(m, p)| json!({"module": m, "prompt": p}))
        .collect();
    format!(
        "{}\n",
        serde_json::to_string_pretty(
            &json!({"schema_version": "pdd.bindings.v1", "modules": rows})
        )
        .unwrap()
    )
}

fn by_path<'a>(map: &'a Value, path: &str) -> &'a Value {
    map["modules"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m["path"] == path)
        .unwrap_or_else(|| panic!("module {path} missing: {map}"))
}

fn legacy(prompt: &str, hash: &str, body: &str) -> String {
    format!("// Generated from {prompt} (sha256: {hash}).\n{body}")
}

// ---------------------------------------------------------------- status --changed

#[test]
fn diff_summary_counts_lines_and_names_polyglot_symbols() {
    let summary = |text: &str| {
        let s = extract_diff_summary(text);
        let syms: Vec<(String, String)> = s
            .changed_symbols()
            .iter()
            .map(|c| (c.kind().to_string(), c.symbol().to_string()))
            .collect();
        (s.added(), s.removed(), syms)
    };
    let js = "diff --git a/src/math.mjs b/src/math.mjs\n--- a/src/math.mjs\n+++ b/src/math.mjs\n@@ -1,4 +1,5 @@\n-export function oldHelper(a) { return a; }\n-export function computeTotal(items) { return items.length; }\n+export function computeTotal(items, tax) { return items.length + tax; }\n+export const MAX_TOTAL = 1000;\n+export async function syncTotals() {}";
    let poly = "+def calc_fee(amount):\n-class LegacyFee:\n+func ParseHeader(raw string) error {\n+pub async fn verify_pin() -> bool {";
    let s = |k: &str, n: &str| (k.to_string(), n.to_string());
    for (text, want) in [
        (
            js,
            (
                3,
                2,
                vec![
                    s("added", "MAX_TOTAL"),
                    s("updated", "computeTotal"),
                    s("removed", "oldHelper"),
                    s("added", "syncTotals"),
                ],
            ),
        ),
        (
            poly,
            (
                3,
                1,
                vec![
                    s("removed", "LegacyFee"),
                    s("added", "ParseHeader"),
                    s("added", "calc_fee"),
                    s("added", "verify_pin"),
                ],
            ),
        ),
    ] {
        assert_eq!(summary(text), want);
    }
}

#[test]
fn status_changed_maps_working_tree_range_and_prompt_edits_without_writing() {
    let prompt = "# Billing\n\nOwn `src/billing.mjs`.\n\n## Domain decisions\n\n- Amounts use integer cents.\n";
    let hash = prompt_header_hash(prompt);
    let body = "export function totalCents(items) { return items.length * 100; }\n";
    let repo = Repo::new(&[
        ("prompts/billing.prompt.md", prompt),
        (
            "src/billing.mjs",
            &legacy("prompts/billing.prompt.md", &hash, body),
        ),
        ("README.md", "# Demo\n"),
    ]);

    let clean = repo.map(&["status", "--changed", "--json"], 0);
    assert_eq!(clean["prompts"], json!([]));
    assert_eq!(clean["modules"], json!([]));
    let (_, text, _) = repo.pdd(&["status", "--changed"]);
    assert!(text.contains("no touched files in scope"), "{text}");

    repo.write(
        "src/billing.mjs",
        &legacy(
            "prompts/billing.prompt.md",
            &hash,
            &format!(
                "{body}export function applyCap(cents, max) {{ return Math.min(cents, max); }}\n"
            ),
        ),
    );
    repo.write("src/legacy.py", "def legacy_helper():\n    return 1\n");
    repo.write("README.md", "# Demo updated\n");
    let dirty = repo.map(&["status", "--changed", "--json"], 0);
    assert_eq!(dirty["scope"]["kind"], "working-tree");
    assert_eq!(dirty["prompts"][0]["prompt"], "prompts/billing.prompt.md");
    assert_eq!(dirty["prompts"][0]["status"], "changed");
    assert_eq!(dirty["modules"][0]["diff_stats"]["added"], 1);
    assert_eq!(
        dirty["modules"][0]["changed_symbols"],
        json!([{"kind": "added", "symbol": "applyCap"}])
    );
    assert_eq!(
        dirty["unowned"],
        json!([{"path": "src/legacy.py", "reason": "no owning prompt"}])
    );
    let (_, text, _) = repo.pdd(&["status", "--changed"]);
    assert!(
        text.contains("prompts/billing.prompt.md [changed]"),
        "{text}"
    );
    assert!(
        text.contains("reminder: Verify prompts/billing.prompt.md still matches src/billing.mjs"),
        "{text}"
    );

    repo.commit("add applyCap");
    let ranged = repo.map(&["status", "--from", "HEAD~1", "--json"], 0);
    assert_eq!(ranged["scope"]["kind"], "from");
    assert_eq!(ranged["scope"]["range"], "HEAD~1..HEAD");
    assert_eq!(ranged["modules"][0]["path"], "src/billing.mjs");
    assert_eq!(
        ranged["modules"][0]["changed_symbols"],
        json!([{"kind": "added", "symbol": "applyCap"}])
    );

    repo.write(
        "prompts/billing.prompt.md",
        &prompt.replace("integer cents.", "integer cents with cap."),
    );
    let stale = repo.map(&["status", "--changed", "--json"], 0);
    assert_eq!(by_path(&stale, "src/billing.mjs")["status"], "prompt-stale");
    assert!(
        !repo.path(".pdd/sync").exists(),
        "read-only status must not create .pdd/sync"
    );
}

#[test]
fn status_check_passes_current_and_code_only_edits_fails_stale_hash_and_files_is_removed() {
    let prompt = "# App\n\nOwn `src/app.mjs`.\n";
    let hash = prompt_header_hash(prompt);
    let repo = Repo::new(&[
        ("prompts/app.prompt.md", prompt),
        (
            "src/app.mjs",
            &legacy(
                "prompts/app.prompt.md",
                &hash,
                "export function run() { return 1; }\n",
            ),
        ),
        ("README.md", "# App\n"),
    ]);

    let plan = repo.map(
        &["status", "--changed", "src/app.mjs", "README.md", "--json"],
        0,
    );
    assert_eq!(plan["modules"][0]["status"], "current");
    assert_eq!(
        plan["unowned"],
        json!([{"path": "README.md", "reason": "no owning prompt"}])
    );
    assert_eq!(
        repo.code(&["status", "src/app.mjs", "--check", "--json"]),
        0
    );

    // A code-only edit is an advisory reminder, not a failure.
    repo.write(
        "src/app.mjs",
        &legacy(
            "prompts/app.prompt.md",
            &hash,
            "export function run() { return 2; }\n",
        ),
    );
    let (code, out, err) = repo.pdd(&["status", "--changed", "--check", "--json"]);
    assert_eq!(code, 0, "{out}{err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(doc["check"]["ok"], true);
    assert_eq!(doc["check"]["drifted"], json!([]));
    let map = &doc["changed_map"];
    assert_eq!(map["ok"], true);
    assert_eq!(map["modules"][0]["status"], "changed");
    assert_eq!(map["reminders"].as_array().unwrap().len(), 1);
    assert!(map["reminders"][0]["message"]
        .as_str()
        .unwrap()
        .contains("Verify prompts/app.prompt.md still matches src/app.mjs"));

    // A stale legacy (sha256: ...) header fails --check with exit 1.
    repo.write(
        "prompts/app.prompt.md",
        "# App\n\nOwn `src/app.mjs`.\n\nUpdated rule.\n",
    );
    let (code, out, _) = repo.pdd(&["status", "--check", "--json"]);
    assert_eq!(code, 1, "{out}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(doc["check"]["ok"], false);
    assert_eq!(doc["check"]["exit_code"], 1);
    assert_eq!(doc["changed_map"]["ok"], false);
    assert_eq!(doc["changed_map"]["drifted"][0]["status"], "prompt-stale");
    repo.write("prompts/app.prompt.md", prompt);

    let (code, out, err) = repo.pdd(&["files", "--json"]);
    assert_eq!(code, 2);
    assert_eq!(out, "");
    assert!(err.contains("pdd status --files"), "{err}");
    assert!(!repo.path(".pdd/sync").exists());
    assert_eq!(
        fs::read_to_string(repo.path("prompts/app.prompt.md")).unwrap(),
        prompt
    );
}

#[test]
fn status_changed_refuses_unsafe_scopes_and_files_with_exit_2() {
    let repo = Repo::new(&[
        ("prompts/core.prompt.md", "# Core\n\nOwn `src/core.mjs`.\n"),
        ("src/core.mjs", "export const ok = true;\n"),
    ]);
    for (args, word) in [
        (
            &["status", "--from", "--exec=sh"][..],
            "Invalid --from range",
        ),
        (&["status", "--from", "a...b"], "Invalid --from range"),
        (
            &["status", "--changed", "src/core.mjs", "--from", "HEAD~1"],
            "--from",
        ),
        (&["status", "--changed", "--", "-evil"], "-evil"),
        (&["status", "--changed", "../escape.mjs"], "../escape.mjs"),
        (&["status", "--changed", "--all", "--branch"], "--branch"),
    ] {
        let (code, _, err) = repo.pdd(args);
        assert_eq!(code, 2, "{args:?}");
        assert!(err.contains(word), "{args:?}: {err}");
    }

    // Secret, symlink and binary explicit files are refused; an untracked binary is skipped.
    repo.write(".env", "API_KEY=secret\n");
    assert_eq!(repo.code(&["status", "--changed", ".env"]), 2);
    repo.rm(".env");
    repo.link("src/core.mjs", "src/link.mjs");
    assert_eq!(repo.code(&["status", "--changed", "src/link.mjs"]), 2);
    repo.rm("src/link.mjs");
    fs::write(repo.path("logo.bin"), [0x89u8, 0x50, 0x00, 0x47]).unwrap();
    assert_eq!(repo.code(&["status", "--changed", "logo.bin"]), 2);
    let bin = repo.map(&["status", "--changed", "--json"], 0);
    assert_eq!(
        bin["unowned"],
        json!([{"path": "logo.bin", "reason": "binary file (skipped)"}])
    );
    repo.rm("logo.bin");

    // Malformed bindings and symlinked config files fail closed.
    repo.write("pdd-bindings.json", "{not-json");
    assert_eq!(repo.code(&["status", "--changed", "src/core.mjs"]), 2);
    repo.rm("pdd-bindings.json");
    for cfg in ["pdd.json", "pdd-workspace.json"] {
        repo.link("prompts/core.prompt.md", cfg);
        assert_eq!(
            repo.code(&["status", "--changed", "src/core.mjs"]),
            2,
            "{cfg}"
        );
        repo.rm(cfg);
    }

    // A misplaced test prompt is a plain failure (exit 1).
    repo.write("prompts/core.test.prompt.md", "# Bad test prompt\n");
    assert_eq!(
        repo.code(&["status", "--changed", "prompts/core.test.prompt.md"]),
        1
    );
    repo.rm("prompts/core.test.prompt.md");

    let non_git = tempfile::tempdir().unwrap();
    let (code, _, err) = repo.pdd_in(non_git.path(), &["status", "--changed"]);
    assert_eq!(code, 2);
    assert!(
        err.contains("needs a Git repository") && err.contains("git init"),
        "{err}"
    );
}

#[test]
fn status_check_accepts_hashless_headers_bindings_and_co_changed_branches() {
    // Test A: hashless headers and bindings are current; config and docs files are not "unowned".
    let repo = Repo::new(&[
        ("prompts/app.prompt.md", "# App\n\nOwn `src/app.mjs`.\n\n## Domain decisions\n- Return version string.\n"),
        ("prompts/rules.prompt.md", "# Rules\n\nOwn `config/rules.json`.\n\n## Domain decisions\n- Limit is 10.\n"),
        ("src/app.mjs", "// Prompt: prompts/app.prompt.md\n\nexport function version() { return \"0.1.50\"; }\n"),
        ("config/rules.json", "{\"limit\": 10}\n"),
        ("pdd-bindings.json", &bindings(&[("config/rules.json", "prompts/rules.prompt.md")])),
        ("tests/app.test.mjs", "export const ok = true;\n"),
        ("docs/guide.md", "# User Guide\n"),
        ("user_stories/app.md", "# Story\n"),
        ("package.json", "{\"name\":\"demo\",\"private\":true}\n"),
        (".github/workflows/ci.yml", "name: CI\n"),
    ]);
    repo.write(".local/config", "theme=dark\n");
    let all = repo.map(&["status", "--changed", "--all", "--check", "--json"], 0);
    assert_eq!(all["ok"], true);
    assert_eq!(all["scope"]["kind"], "all");
    for key in ["drifted", "reminders", "unowned"] {
        assert_eq!(all[key], json!([]), "{key}");
    }
    assert_eq!(by_path(&all, "src/app.mjs")["status"], "current");
    assert_eq!(by_path(&all, "src/app.mjs")["header_state"], "none");
    assert_eq!(by_path(&all, "config/rules.json")["status"], "current");
    assert_eq!(by_path(&all, "config/rules.json")["source"], "binding");
    repo.rm(".local/config");

    // Test B: code and prompt changed together on a branch are reconciled.
    let base = repo.git(&["rev-parse", "HEAD"]);
    repo.git(&["checkout", "-q", "-b", "feat/co-change"]);
    repo.write(
        "prompts/app.prompt.md",
        "# App\n\nOwn `src/app.mjs`.\n\n## Domain decisions\n- Return semver.\n",
    );
    repo.write(
        "src/app.mjs",
        "// Prompt: prompts/app.prompt.md\n\nexport function version() { return \"0.2.0\"; }\n",
    );
    repo.write(
        "prompts/rules.prompt.md",
        "# Rules\n\nOwn `config/rules.json`.\n\n## Domain decisions\n- Limit is 20.\n",
    );
    repo.write("config/rules.json", "{\"limit\": 20}\n");
    repo.commit("update code and prompts together");
    let range = format!("{base}..HEAD");
    let co = repo.map(&["status", "--from", &range, "--check", "--json"], 0);
    assert_eq!(co["drifted"], json!([]));
    assert_eq!(co["reminders"], json!([]));
    assert_eq!(by_path(&co, "src/app.mjs")["status"], "reconciled");
    assert_eq!(by_path(&co, "config/rules.json")["status"], "reconciled");
    assert!(co["prompts"]
        .as_array()
        .unwrap()
        .iter()
        .all(|p| p["status"] == "reconciled" && p["prompt_changed"] == true));

    // A bare --check on a clean committed branch widens to the branch.
    let (code, out, err) = repo.pdd(&["status", "--check", "--json"]);
    assert_eq!(code, 0, "{out}{err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(doc["changed_map"]["scope"]["kind"], "branch");
    assert_eq!(doc["changed_map"]["scope"]["widened_from"], "working-tree");
    let changed = doc["changed"].as_array().unwrap();
    for p in ["src/app.mjs", "prompts/app.prompt.md"] {
        assert!(changed.contains(&json!(p)), "{p} not in {changed:?}");
    }
}

#[test]
fn status_check_code_only_edits_give_reminders_naming_the_owning_prompt() {
    let repo = Repo::new(&[
        ("prompts/calc.prompt.md", "# Calc\n\nOwn `src/calc.mjs`.\n"),
        (
            "src/calc.mjs",
            "// Prompt: prompts/calc.prompt.md\n\nexport function sum(a, b) { return a + b; }\n",
        ),
        (
            "prompts/flags.prompt.md",
            "# Flags\n\nOwn `config/flags.json`.\n",
        ),
        ("config/flags.json", "{\"strict\": false}\n"),
        (
            "pdd-bindings.json",
            &bindings(&[("config/flags.json", "prompts/flags.prompt.md")]),
        ),
    ]);
    repo.write("src/calc.mjs", "// Prompt: prompts/calc.prompt.md\n\nexport function sum(a, b) { return Number(a) + Number(b); }\n");
    repo.write("config/flags.json", "{\"strict\": true}\n");

    let map = repo.map(&["status", "--changed", "--check", "--json"], 0);
    assert_eq!(map["drifted"], json!([]));
    let reminders = map["reminders"].as_array().unwrap();
    assert_eq!(reminders.len(), 2);
    for (path, owner) in [
        ("src/calc.mjs", "prompts/calc.prompt.md"),
        ("config/flags.json", "prompts/flags.prompt.md"),
    ] {
        let r = reminders.iter().find(|r| r["path"] == path).unwrap();
        assert_eq!(r["owner"], owner);
        assert!(r["message"]
            .as_str()
            .unwrap()
            .contains(&format!("Verify {owner} still matches {path}")));
    }
    let (code, text, _) = repo.pdd(&["status", "--changed", "--check"]);
    assert_eq!(code, 0);
    assert!(text.contains("prompts/calc.prompt.md [changed]"), "{text}");
    assert!(
        text.contains("reminder: Verify prompts/flags.prompt.md still matches config/flags.json"),
        "{text}"
    );

    let all = repo.map(&["status", "--changed", "--all", "--check", "--json"], 0);
    assert_eq!(by_path(&all, "src/calc.mjs")["status"], "changed");
}

#[test]
fn status_check_fails_broken_links_dangling_bindings_and_stale_hashes() {
    // Owning prompt deleted (uncommitted) or never existed (widened scope): prompt-missing, exit 1.
    let deleted = Repo::new(&[
        ("prompts/auth.prompt.md", "# Auth\n\nOwn `src/auth.mjs`.\n"),
        (
            "src/auth.mjs",
            "// Prompt: prompts/auth.prompt.md\n\nexport const check = () => true;\n",
        ),
    ]);
    deleted.rm("prompts/auth.prompt.md");
    let (code, out, err) = deleted.pdd(&["status", "--changed", "--check"]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(
        out.contains("Owning prompt is missing or unreadable: prompts/auth.prompt.md"),
        "{out}"
    );
    assert!(out.contains("src/auth.mjs [prompt-missing]"), "{out}");

    let ghost = Repo::new(&[(
        "src/orphan.mjs",
        "// Prompt: prompts/ghost.prompt.md\n\nexport const x = 1;\n",
    )]);
    let (code, out, _) = ghost.pdd(&["status", "--check"]);
    assert_eq!(code, 1);
    assert!(out.contains("prompts/ghost.prompt.md"), "{out}");

    let missing_bound = Repo::new(&[
        ("config/policy.json", "{\"allow\": true}\n"),
        (
            "pdd-bindings.json",
            &bindings(&[("config/policy.json", "prompts/missing-policy.prompt.md")]),
        ),
    ]);
    let (code, out, _) = missing_bound.pdd(&["status", "--check"]);
    assert_eq!(code, 1);
    assert!(
        out.contains("Owning prompt is missing or unreadable: prompts/missing-policy.prompt.md"),
        "{out}"
    );

    let old = "# Tax\n\nOwn `src/tax.mjs`.\n\n## Domain decisions\n- Rate is 10%.\n";
    let stale = Repo::new(&[
        ("prompts/tax.prompt.md", &old.replace("10%", "15%")),
        (
            "src/tax.mjs",
            &legacy(
                "prompts/tax.prompt.md",
                &prompt_header_hash(old),
                "\nexport const tax = 1;\n",
            ),
        ),
    ]);
    let map = stale.map(&["status", "--check", "--json"], 1);
    assert_eq!(map["ok"], false);
    assert_eq!(
        map["drifted"],
        json!([{"path": "src/tax.mjs", "owner": "prompts/tax.prompt.md", "status": "prompt-stale"}])
    );

    // A bound file deleted (uncommitted, then committed) stays a failure in every scope.
    let dangling = Repo::new(&[
        (
            "prompts/data.prompt.md",
            "# Data\n\nOwn `config/data.json`.\n",
        ),
        ("config/data.json", "{\"v\": 1}\n"),
        (
            "pdd-bindings.json",
            &bindings(&[("config/data.json", "prompts/data.prompt.md")]),
        ),
    ]);
    dangling.rm("config/data.json");
    let map = dangling.map(&["status", "--check", "--json"], 1);
    assert_eq!(map["drifted"][0]["path"], "config/data.json");
    assert_eq!(map["drifted"][0]["status"], "deleted");
    dangling.commit("delete bound file without cleaning bindings");
    for args in [
        &["status", "--changed", "--all", "--check", "--json"][..],
        &["status", "--check", "--json"],
    ] {
        assert_eq!(
            dangling.map(args, 1)["drifted"][0]["status"],
            "deleted",
            "{args:?}"
        );
    }

    // A binding to a non-prompt file fails --check.
    let non_prompt = Repo::new(&[
        ("prompts/app.prompt.md", "# App\n\nOwn `src/app.mjs`.\n"),
        (
            "src/app.mjs",
            "// Prompt: prompts/app.prompt.md\n\nexport const ok = 1;\n",
        ),
        ("config/rules.json", "{\"a\": 1}\n"),
        ("README.md", "# Readme\n"),
        ("pdd-bindings.json", &bindings(&[])),
    ]);
    non_prompt.write(
        "src/app.mjs",
        "// Prompt: prompts/app.prompt.md\n\nexport const ok = 2;\n",
    );
    non_prompt.write(
        "pdd-bindings.json",
        &bindings(&[("config/rules.json", "README.md")]),
    );
    let (code, out, err) = non_prompt.pdd(&["status", "--check"]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(
        err.contains("Owning prompt path is invalid: README.md"),
        "{err}"
    );

    // A committed symlink as a bound module fails closed (exit 2).
    let linked = Repo::new(&[
        (
            "prompts/rules.prompt.md",
            "# Rules\n\nOwn `config/rules.json`.\n",
        ),
        ("config/real.json", "{\"ok\": true}\n"),
        (
            "pdd-bindings.json",
            &bindings(&[("config/rules.json", "prompts/rules.prompt.md")]),
        ),
    ]);
    linked.link("config/real.json", "config/rules.json");
    linked.commit("commit symlinked bound module");
    let (code, _, err) = linked.pdd(&["status", "--changed", "--all", "--check"]);
    assert_eq!(code, 2);
    assert!(
        err.contains("Symlinks are not allowed: config/rules.json"),
        "{err}"
    );
}

#[test]
fn status_check_never_false_green_on_clean_branches_or_with_untracked_local_files() {
    // #3630: a stale legacy hash on a single-branch clean repo widens to --all and fails.
    let old = "# Billing\n\nOwn `src/billing.mjs`.\n\n## Domain decisions\n- Integer cents.\n";
    let repo = Repo::new(&[
        ("prompts/billing.prompt.md", old),
        (
            "src/billing.mjs",
            &legacy(
                "prompts/billing.prompt.md",
                &prompt_header_hash(old),
                "\nexport const cents = n => n * 100;\n",
            ),
        ),
    ]);
    let current = repo.map(&["status", "--check", "--json"], 0);
    assert_eq!(current["scope"]["kind"], "all");
    assert_eq!(current["scope"]["widened_from"], "working-tree");

    // A co-changed hashless module on a clean branch is reconciled (exit 0) ...
    repo.git(&["checkout", "-q", "-b", "feat/branch"]);
    repo.write(
        "prompts/ledger.prompt.md",
        "# Ledger\n\nOwn `src/ledger.mjs`.\n",
    );
    repo.write(
        "src/ledger.mjs",
        "// Prompt: prompts/ledger.prompt.md\n\nexport const append = e => [e];\n",
    );
    repo.commit("add ledger");
    let branch = repo.map(&["status", "--check", "--json"], 0);
    assert_eq!(branch["scope"]["kind"], "branch");
    assert_eq!(by_path(&branch, "src/ledger.mjs")["status"], "reconciled");

    // ... but a committed stale hash on the branch fails (exit 1), in every scope.
    repo.write(
        "prompts/billing.prompt.md",
        &old.replace("Integer cents.", "Integer cents with tax."),
    );
    repo.commit("stale billing prompt hash");
    let branch = repo.map(&["status", "--check", "--json"], 1);
    assert_eq!(branch["scope"]["kind"], "branch");
    assert_eq!(branch["scope"]["widened_from"], "working-tree");
    let explicit_branch = repo.map(&["status", "--branch", "--json"], 0);
    assert_eq!(explicit_branch["scope"]["kind"], "branch");
    let all = repo.map(&["status", "--changed", "--all", "--check", "--json"], 1);
    assert_eq!(by_path(&all, "src/billing.mjs")["status"], "prompt-stale");
    assert_eq!(by_path(&all, "src/ledger.mjs")["status"], "current");

    // Test E: one untracked non-module file never narrows the check; an unowned product file stays listed.
    for (rel, text, unowned) in [
        (".local/config", "debug=1\n", json!([])),
        (
            "src/legacy.py",
            "def legacy():\n    return 1\n",
            json!([{"path": "src/legacy.py", "reason": "no owning prompt"}]),
        ),
    ] {
        repo.write(rel, text);
        let widened = repo.map(&["status", "--check", "--json"], 1);
        assert_eq!(widened["scope"]["kind"], "all", "{rel}");
        assert_eq!(widened["scope"]["widened_from"], "working-tree", "{rel}");
        assert_eq!(widened["drifted"][0]["path"], "src/billing.mjs", "{rel}");
        assert_eq!(widened["unowned"], unowned, "{rel}");
        repo.rm(rel);
    }

    // An untracked secret or symlink fails closed before widening.
    repo.write(".env", "SECRET=1\n");
    assert_eq!(repo.code(&["status", "--check"]), 2);
    repo.rm(".env");
    repo.link("src/billing.mjs", "src/sneaky.mjs");
    assert_eq!(repo.code(&["status", "--check"]), 2);
    repo.rm("src/sneaky.mjs");

    // A committed module with a missing prompt plus an untracked file still fails, healthy rows stay visible.
    let broken = Repo::new(&[
        ("prompts/app.prompt.md", "# App\n\nOwn `src/app.mjs`.\n"),
        (
            "src/app.mjs",
            "// Prompt: prompts/app.prompt.md\n\nexport const ok = true;\n",
        ),
    ]);
    broken.git(&["checkout", "-q", "-b", "feat/broken-link"]);
    broken.write(
        "src/broken.mjs",
        "// Prompt: prompts/deleted.prompt.md\n\nexport const x = 1;\n",
    );
    broken.commit("add module pointing to missing prompt");
    broken.write(".local/config", "local=true\n");
    let map = broken.map(&["status", "--check", "--json"], 1);
    assert_eq!(
        map["drifted"],
        json!([{"path": "src/broken.mjs", "owner": "prompts/deleted.prompt.md", "status": "prompt-missing"}])
    );
    assert_eq!(by_path(&map, "src/app.mjs")["status"], "current");

    // Prompt-first PR (new prompt, no code yet) passes; explicit files with dirty code only are `changed`.
    broken.rm(".local/config");
    broken.git(&["checkout", "-q", "main"]);
    broken.write("prompts/next.prompt.md", "# Next\n\nOwn `src/next.mjs`.\n");
    assert_eq!(broken.code(&["status", "--check"]), 0);
    broken.write(
        "src/app.mjs",
        "// Prompt: prompts/app.prompt.md\n\nexport const ok = false;\n",
    );
    let mixed = broken.map(
        &[
            "status",
            "--changed",
            "src/app.mjs",
            "prompts/app.prompt.md",
            "--check",
            "--json",
        ],
        0,
    );
    assert_eq!(mixed["modules"][0]["status"], "changed");
    assert_eq!(mixed["reminders"].as_array().unwrap().len(), 1);
}

#[test]
fn status_all_reports_real_unowned_product_files_and_skips_tests_docs_configs_and_ignores() {
    let repo = Repo::new(&[
        ("prompts/core.prompt.md", "# Core\n\nOwn `src/core.mjs`.\n"),
        (
            "src/core.mjs",
            "// Prompt: prompts/core.prompt.md\n\nexport const core = 1;\n",
        ),
        ("src/legacy.py", "def legacy():\n    return 42\n"),
        ("src/license.py", "def verify_license():\n    return True\n"),
        ("src/notice.mjs", "export const notice = \"ok\";\n"),
        (
            "src/authors.go",
            "package main\nfunc Authors() []string { return nil }\n",
        ),
        (
            "src/generated/client.py",
            "def generated():\n    return 0\n",
        ),
        (
            "tests/test_legacy.py",
            "def test_legacy():\n    assert True\n",
        ),
        ("docs/guide.md", "# Guide\n"),
        ("user_stories/core.md", "# Core story\n"),
        ("pdd-bindings.json", &bindings(&[])),
        ("pdd.json", "{\"ignore\": [\"src/generated/**\"]}\n"),
        ("package.json", "{\"name\":\"demo\"}\n"),
        ("package-lock.json", "{\"lockfileVersion\":3}\n"),
        ("eslint.config.mjs", "export default [];\n"),
        ("Makefile", "all:\n\techo ok\n"),
        ("Dockerfile", "FROM node:22\n"),
        ("Dockerfile.prod", "FROM node:22-alpine\n"),
        ("LICENSE", "MIT\n"),
        (".github/workflows/test.yml", "name: Test\n"),
        (".local/config", "x=1\n"),
    ]);
    repo.link("docs/guide.md", "CLAUDE.md");
    repo.commit("add non-product doc symlink");
    let map = repo.map(&["status", "--changed", "--all", "--check", "--json"], 0);
    let unowned: Vec<&str> = map["unowned"]
        .as_array()
        .unwrap()
        .iter()
        .map(|u| {
            assert_eq!(u["reason"], "no owning prompt");
            u["path"].as_str().unwrap()
        })
        .collect();
    assert_eq!(
        unowned,
        [
            "src/authors.go",
            "src/legacy.py",
            "src/license.py",
            "src/notice.mjs"
        ]
    );

    repo.write(
        "pdd-workspace.json",
        "{\"allowed_paths\": [\"src/core.mjs\", \"prompts/\"]}\n",
    );
    let ws = repo.map(&["status", "--changed", "--all", "--check", "--json"], 0);
    assert_eq!(ws["unowned"], json!([]));
}

#[test]
fn status_prompt_only_edits_give_prompt_changed_reminders_in_every_scope() {
    let v1 = "# Tempconv\n\nOwn `tempconv.mjs` and `config/units.json`.\n\n## Domain decisions\n- Accept numbers.\n";
    let repo = Repo::new(&[
        ("prompts/tempconv.prompt.md", v1),
        ("tempconv.mjs", "// Generated from prompts/tempconv.prompt.md\n\nexport const toF = c => (c * 9) / 5 + 32;\n"),
        ("config/units.json", "{\"default\":\"C\"}\n"),
        ("pdd-bindings.json", &bindings(&[("config/units.json", "prompts/tempconv.prompt.md")])),
    ]);
    repo.write(
        "prompts/tempconv.prompt.md",
        &v1.replace("Accept numbers.", "Accept only finite numbers."),
    );
    let msg = |path: &str| {
        format!("prompts/tempconv.prompt.md changed; regenerate or verify {path} (OK when the edit does not change behavior).")
    };
    let reminder = |path: &str| json!({"path": path, "owner": "prompts/tempconv.prompt.md", "status": "prompt-changed", "message": msg(path)});

    let (code, text, _) = repo.pdd(&["status", "--changed"]);
    assert_eq!(code, 0);
    for line in [
        "prompts/tempconv.prompt.md [prompt-changed]".to_string(),
        "tempconv.mjs [prompt-changed] (+0/-0)".to_string(),
        format!("reminder: {}", msg("config/units.json")),
    ] {
        assert!(text.contains(&line), "{line}\n{text}");
    }
    for args in [
        &["status", "--changed", "--json"][..],
        &["status", "--check", "--json"],
        &["status", "--changed", "--all", "--check", "--json"],
        &[
            "status",
            "--changed",
            "prompts/tempconv.prompt.md",
            "--json",
        ],
    ] {
        let map = repo.map(args, 0);
        assert_eq!(map["drifted"], json!([]), "{args:?}");
        assert_eq!(map["prompts"][0]["status"], "prompt-changed", "{args:?}");
        assert_eq!(map["prompts"][0]["prompt_changed"], true, "{args:?}");
        assert_eq!(
            map["prompts"][0]["instructions"],
            json!([msg("config/units.json"), msg("tempconv.mjs")]),
            "{args:?}"
        );
        assert_eq!(
            map["reminders"],
            json!([reminder("config/units.json"), reminder("tempconv.mjs")]),
            "{args:?}"
        );
    }
    let one = repo.map(&["status", "--changed", "tempconv.mjs", "--json"], 0);
    assert_eq!(one["scope"]["files"], json!(["tempconv.mjs"]));
    assert_eq!(one["reminders"], json!([reminder("tempconv.mjs")]));

    // Committed prompt-only edit on a branch: every scope still says prompt-changed.
    repo.git(&["checkout", "-q", "-b", "feat/prompt-only"]);
    repo.commit("tighten tempconv prompt rule");
    for args in [
        &["status", "--changed", "--json"][..],
        &["status", "--check", "--json"],
        &["status", "--branch", "--json"],
        &["status", "--from", "main..HEAD", "--json"],
    ] {
        let map = repo.map(args, 0);
        assert_eq!(map["prompts"][0]["status"], "prompt-changed", "{args:?}");
        assert_eq!(map["reminders"].as_array().unwrap().len(), 2, "{args:?}");
    }

    // Editing one sibling reconciles it; editing both clears every reminder.
    repo.write(
        "tempconv.mjs",
        "// Generated from prompts/tempconv.prompt.md\n\nexport const toF = c => c;\n",
    );
    let partial = repo.map(&["status", "--branch", "--check", "--json"], 0);
    assert_eq!(by_path(&partial, "tempconv.mjs")["status"], "reconciled");
    assert_eq!(
        by_path(&partial, "config/units.json")["status"],
        "prompt-changed"
    );
    assert_eq!(partial["reminders"], json!([reminder("config/units.json")]));
    repo.write("config/units.json", "{\"default\":\"C\",\"strict\":true}\n");
    let both = repo.map(&["status", "--branch", "--check", "--json"], 0);
    assert_eq!(both["prompts"][0]["status"], "reconciled");
    assert_eq!(both["reminders"], json!([]));
}

#[test]
fn status_failures_take_precedence_over_prompt_changed_and_multi_owner_rows_stay_separate() {
    let v1 =
        "# Mixed\n\nOwn `src/stale.mjs` and `src/modern.mjs`.\n\n## Domain decisions\n- Rule v1.\n";
    let repo = Repo::new(&[
        ("prompts/mixed.prompt.md", v1),
        ("src/stale.mjs", &legacy("prompts/mixed.prompt.md", &prompt_header_hash(v1), "\nexport const stale = 1;\n")),
        ("src/modern.mjs", "// Prompt: prompts/mixed.prompt.md\n\nexport const modern = 1;\n"),
        ("prompts/alpha.prompt.md", "# Alpha\n\nOwn `src/shared.mjs`.\n"),
        ("prompts/beta.prompt.md", "# Beta\n\nOwn `src/shared.mjs`.\n"),
        ("src/shared.mjs", "// Prompt: prompts/alpha.prompt.md\n// Prompt: prompts/beta.prompt.md\n\nexport const shared = 1;\n"),
        ("prompts/bound.prompt.md", "# Bound\n\nOwn `config/bound.json`.\n"),
        ("config/bound.json", "{\"enabled\":true}\n"),
        ("pdd-bindings.json", &bindings(&[("config/bound.json", "prompts/bound.prompt.md")])),
    ]);

    // Stale legacy hash beats prompt-changed; the modern sibling still gets a reminder.
    repo.write(
        "prompts/mixed.prompt.md",
        &v1.replace("Rule v1.", "Rule v2."),
    );
    let mixed = repo.map(&["status", "--check", "--json"], 1);
    assert_eq!(mixed["prompts"][0]["status"], "prompt-stale");
    assert_eq!(
        mixed["drifted"],
        json!([{"path": "src/stale.mjs", "owner": "prompts/mixed.prompt.md", "status": "prompt-stale"}])
    );
    assert_eq!(mixed["reminders"][0]["path"], "src/modern.mjs");
    assert_eq!(mixed["reminders"][0]["status"], "prompt-changed");
    repo.write("prompts/mixed.prompt.md", v1);

    // One row per (module, owner).
    let owner_status = |map: &Value, owner: &str| {
        map["modules"]
            .as_array()
            .unwrap()
            .iter()
            .find(|m| m["owner"] == owner)
            .unwrap()["status"]
            .clone()
    };
    repo.write(
        "prompts/alpha.prompt.md",
        "# Alpha\n\nOwn `src/shared.mjs`.\n\nUpdated rule.\n",
    );
    let multi = repo.map(&["status", "--check", "--json"], 0);
    assert_eq!(
        owner_status(&multi, "prompts/alpha.prompt.md"),
        "prompt-changed"
    );
    assert_eq!(owner_status(&multi, "prompts/beta.prompt.md"), "current");
    repo.write("src/shared.mjs", "// Prompt: prompts/alpha.prompt.md\n// Prompt: prompts/beta.prompt.md\n\nexport const shared = 2;\n");
    let co = repo.map(&["status", "--changed", "src/shared.mjs", "--json"], 0);
    assert_eq!(owner_status(&co, "prompts/alpha.prompt.md"), "reconciled");
    assert_eq!(owner_status(&co, "prompts/beta.prompt.md"), "changed");
    assert_eq!(co["reminders"][0]["owner"], "prompts/beta.prompt.md");
    repo.git(&[
        "checkout",
        "--",
        "prompts/alpha.prompt.md",
        "src/shared.mjs",
    ]);

    // A deleted bound module beats prompt-changed and gives no reminder.
    repo.write(
        "prompts/bound.prompt.md",
        "# Bound\n\nOwn `config/bound.json`.\n\nUpdated.\n",
    );
    repo.rm("config/bound.json");
    let deleted = repo.map(&["status", "--check", "--json"], 1);
    assert_eq!(
        deleted["drifted"],
        json!([{"path": "config/bound.json", "owner": "prompts/bound.prompt.md", "status": "deleted"}])
    );
    assert_eq!(deleted["reminders"], json!([]));
    repo.git(&[
        "checkout",
        "--",
        "prompts/bound.prompt.md",
        "config/bound.json",
    ]);

    // A new prompt with a new untracked module is reconciled.
    repo.write(
        "prompts/newmod.prompt.md",
        "# Newmod\n\nOwn `src/newmod.mjs`.\n",
    );
    repo.write(
        "src/newmod.mjs",
        "// Prompt: prompts/newmod.prompt.md\n\nexport const n = 1;\n",
    );
    let fresh = repo.map(
        &["status", "--changed", "prompts/newmod.prompt.md", "--json"],
        0,
    );
    assert_eq!(fresh["modules"].as_array().unwrap().len(), 1);
    assert_eq!(fresh["modules"][0]["status"], "reconciled");
}

#[test]
fn status_files_scope_matches_working_tree_for_unborn_staged_renamed_and_secret_cases() {
    // Unborn repo: staged/untracked/intent-to-add combinations all read as reconciled.
    for (name, prompt_mode, code_mode) in [
        ("prompt-untracked-code-staged", "", "add"),
        ("prompt-staged-code-untracked", "add", ""),
        ("prompt-intent-code-staged-modified", "intent", "am"),
    ] {
        let repo = Repo::new(&[]);
        repo.write("prompts/calc.prompt.md", "# Calc\n\nOwn `src/calc.mjs`.\n");
        repo.write(
            "src/calc.mjs",
            "// Prompt: prompts/calc.prompt.md\n\nexport const add = (a, b) => a + b;\n",
        );
        match prompt_mode {
            "add" => drop(repo.git(&["add", "prompts/calc.prompt.md"])),
            "intent" => drop(repo.git(&["add", "-N", "prompts/calc.prompt.md"])),
            _ => {}
        }
        if !code_mode.is_empty() {
            repo.git(&["add", "src/calc.mjs"]);
        }
        if code_mode == "am" {
            repo.write("src/calc.mjs", "// Prompt: prompts/calc.prompt.md\n\nexport const add = (a, b) => Number(a) + Number(b);\n");
        }
        for args in [
            &["status", "--changed", "--json"][..],
            &["status", "--changed", "prompts/calc.prompt.md", "--json"],
            &["status", "--changed", "src/calc.mjs", "--check", "--json"],
        ] {
            let map = repo.map(args, 0);
            let m = &map["modules"][0];
            assert_eq!(m["status"], "reconciled", "{name} {args:?}");
            assert_eq!(m["diff_stats"]["added"], 3, "{name} {args:?}");
            assert_eq!(
                m["changed_symbols"],
                json!([{"kind": "added", "symbol": "add"}]),
                "{name}"
            );
            assert_eq!(map["prompts"][0]["prompt_changed"], true, "{name} {args:?}");
            assert_eq!(map["reminders"], json!([]), "{name} {args:?}");
        }
    }

    // A 0-byte staged bound file is `changed`, then `reconciled` once its prompt changes.
    let empty = Repo::new(&[
        ("prompts/base.prompt.md", "# Base\n\nOwn `src/base.mjs`.\n"),
        (
            "src/base.mjs",
            "// Prompt: prompts/base.prompt.md\n\nexport const b = 1;\n",
        ),
    ]);
    empty.write("config/empty.json", "");
    empty.write(
        "pdd-bindings.json",
        &bindings(&[("config/empty.json", "prompts/base.prompt.md")]),
    );
    empty.git(&["add", "config/empty.json", "pdd-bindings.json"]);
    let row = |args: &[&str]| by_path(&empty.map(args, 0), "config/empty.json")["status"].clone();
    for args in [
        &["status", "--changed", "--json"][..],
        &["status", "--changed", "config/empty.json", "--json"],
    ] {
        assert_eq!(row(args), "changed", "{args:?}");
    }
    empty.write(
        "prompts/base.prompt.md",
        "# Base\n\nOwn `src/base.mjs` and `config/empty.json`.\n\nChanged.\n",
    );
    for args in [
        &["status", "--changed", "--json"][..],
        &["status", "--changed", "prompts/base.prompt.md", "--json"],
    ] {
        assert_eq!(row(args), "reconciled", "{args:?}");
    }

    // A rename alone is `changed` with renamed_from; rename plus prompt edit is reconciled,
    // and an unrelated untracked .env only blocks the working-tree scope.
    let ren = Repo::new(&[
        ("prompts/calc.prompt.md", "# Calc\n\nOwn `src/calc.mjs`.\n"),
        (
            "src/calc.mjs",
            "// Prompt: prompts/calc.prompt.md\n\nexport const calc = x => x + 1;\n",
        ),
    ]);
    let clean = ren.map(
        &["status", "--changed", "prompts/calc.prompt.md", "--json"],
        0,
    );
    assert_eq!(clean["modules"][0]["status"], "current");
    assert_eq!(clean["prompts"][0]["prompt_changed"], false);
    ren.git(&["mv", "src/calc.mjs", "src/calc2.mjs"]);
    for args in [
        &["status", "--changed", "--json"][..],
        &["status", "--changed", "src/calc2.mjs", "--json"],
    ] {
        let m = ren.map(args, 0)["modules"][0].clone();
        assert_eq!(m["status"], "changed", "{args:?}");
        assert_eq!(m["renamed_from"], "src/calc.mjs", "{args:?}");
        assert_eq!(
            m["diff_stats"],
            json!({"added": 0, "removed": 0}),
            "{args:?}"
        );
    }
    ren.write("prompts/calc.prompt.md", "# Calc\n\nOwn `src/calc2.mjs`.\n");
    ren.write(".env", "SECRET_TOKEN=do-not-read\n");
    for args in [
        &["status", "--changed", "src/calc2.mjs", "--json"][..],
        &["status", "--changed", "prompts/calc.prompt.md", "--json"],
    ] {
        let map = ren.map(args, 0);
        assert_eq!(map["modules"][0]["status"], "reconciled", "{args:?}");
        assert_eq!(
            map["modules"][0]["renamed_from"], "src/calc.mjs",
            "{args:?}"
        );
    }
    assert_eq!(ren.code(&["status", "--changed", "--json"]), 2);
}

#[test]
fn status_check_skips_fixture_and_example_headers_but_reports_real_missing_prompts() {
    let repo = Repo::new(&[
        ("prompts/app.prompt.md", "# App\n\nOwn `src/app.mjs`.\n"),
        (
            "src/app.mjs",
            "// Prompt: prompts/app.prompt.md\n\nexport const ok = true;\n",
        ),
        (
            "test/fixtures/evidence/python-layout/app/calc.py",
            "# Prompt: prompts/calc.prompt.md\n\ndef add(a, b):\n    return a + b\n",
        ),
        (
            "examples/demo/sample.mjs",
            "// Prompt: prompts/missing-example.prompt.md\n\nexport const demo = 1;\n",
        ),
    ]);
    for args in [
        &["status", "--changed", "--all", "--check", "--json"][..],
        &["status", "--check", "--json"],
    ] {
        let (code, out, err) = repo.pdd(args);
        assert_eq!(code, 0, "{args:?}: {out}{err}");
        let doc: Value = serde_json::from_str(&out).unwrap();
        assert_eq!(doc["check"]["ok"], true);
        let paths: Vec<&Value> = doc["changed_map"]["modules"]
            .as_array()
            .unwrap()
            .iter()
            .map(|m| &m["path"])
            .collect();
        assert_eq!(paths, [&json!("src/app.mjs")], "{args:?}");
    }

    repo.write(
        "src/broken.mjs",
        "// Prompt: prompts/missing-real.prompt.md\n\nexport const broken = 1;\n",
    );
    let plan = repo.map(&["status", "--changed", "--all", "--json"], 0);
    let broken = by_path(&plan, "src/broken.mjs");
    assert_eq!(broken["status"], "prompt-missing");
    assert_eq!(broken["certain"], false);
    let (code, out, _) = repo.pdd(&["status", "--changed", "--all", "--check", "--json"]);
    assert_eq!(code, 1);
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(doc["check"]["ok"], false);
    assert_eq!(
        doc["check"]["drifted"],
        json!([{"path": "src/broken.mjs", "owner": "prompts/missing-real.prompt.md", "status": "prompt-missing"}])
    );
    assert_eq!(
        by_path(&doc["changed_map"], "src/app.mjs")["status"],
        "current"
    );
}

/// A compact slice of the JS formal grid (test/update-sync.formal.test.mjs), run on real Git repos.
#[test]
fn status_grid_single_module_cells_and_two_module_group_precedence() {
    const P: &str = "prompts/spec.prompt.md";
    let old =
        "# Spec\n\nOwn `src/a.mjs` and `config/c.json`.\n\n## Domain decisions\n- Old rule.\n";
    let cur = old.replace("Old rule.", "Current rule.");
    let module = |kind: &str, v: u8| match kind {
        "binding" => format!("{{\"v\": {v}}}\n"),
        "hashless" => format!("// Prompt: {P}\n\nexport const v = {v};\n"),
        "legacy-stale" => legacy(
            P,
            &prompt_header_hash(old),
            &format!("\nexport const v = {v};\n"),
        ),
        "legacy-current" => legacy(
            P,
            &prompt_header_hash(&cur),
            &format!("\nexport const v = {v};\n"),
        ),
        _ => unreachable!(),
    };
    let path_of = |kind: &str| {
        if kind == "binding" {
            "config/c.json"
        } else {
            "src/a.mjs"
        }
    };
    let setup = |mods: &[&str]| {
        let mut files: Vec<(String, String)> = vec![(P.to_string(), cur.clone())];
        for kind in mods {
            files.push((path_of(kind).to_string(), module(kind, 1)));
        }
        if mods.contains(&"binding") {
            files.push((
                "pdd-bindings.json".into(),
                bindings(&[("config/c.json", P)]),
            ));
        }
        let refs: Vec<(&str, &str)> = files
            .iter()
            .map(|(a, b)| (a.as_str(), b.as_str()))
            .collect();
        Repo::new(&refs)
    };
    let reminder = |path: &str, status: &str| match status {
        "changed" => Some(format!(
            "Verify {P} still matches {path} (OK for pure bugfixes or split prompt/code PRs)."
        )),
        "prompt-changed" => Some(format!(
            "{P} changed; regenerate or verify {path} (OK when the edit does not change behavior)."
        )),
        _ => None,
    };

    // (header kind, code edit, prompt edit, delete module, delete prompt) -> module status
    for (kind, code_edit, prompt_edit, del_mod, del_prompt, want) in [
        ("hashless", false, false, false, false, "current"),
        ("hashless", true, false, false, false, "changed"),
        ("hashless", false, true, false, false, "prompt-changed"),
        ("hashless", true, true, false, false, "reconciled"),
        ("binding", true, false, false, false, "changed"),
        ("binding", false, true, false, false, "prompt-changed"),
        ("legacy-current", false, false, false, false, "current"),
        ("legacy-stale", false, false, false, false, "prompt-stale"),
        ("legacy-stale", true, true, false, false, "prompt-stale"),
        ("binding", false, false, true, false, "deleted"),
        ("binding", false, true, true, false, "deleted"),
        ("hashless", false, false, false, true, "prompt-missing"),
        ("binding", false, false, false, true, "prompt-missing"),
    ] {
        let cell = format!("{kind} code={code_edit} prompt={prompt_edit} del_mod={del_mod} del_prompt={del_prompt}");
        let repo = setup(&[kind]);
        let path = path_of(kind);
        if code_edit {
            repo.write(path, &module(kind, 2));
        }
        if prompt_edit {
            repo.write(P, &cur.replace("Current rule.", "Newer rule."));
        }
        if del_mod {
            repo.rm(path);
        }
        if del_prompt {
            // A committed deletion: the prompt is simply missing, not "changed".
            repo.rm(P);
            repo.commit("drop prompt");
        }
        let failing = matches!(want, "deleted" | "prompt-missing" | "prompt-stale");
        for check in [false, true] {
            let mut args = vec!["status", "--changed", "--all", "--json"];
            if check {
                args.push("--check");
            }
            let map = repo.map(&args, if check && failing { 1 } else { 0 });
            let row = by_path(&map, path);
            assert_eq!(row["status"], want, "{cell} check={check}");
            assert_eq!(map["prompts"][0]["status"], want, "{cell}");
            assert_eq!(map["prompts"][0]["prompt_changed"], prompt_edit, "{cell}");
            assert_eq!(row["certain"], want != "prompt-missing", "{cell}");
            assert_eq!(
                map["drifted"].as_array().unwrap().len(),
                usize::from(failing),
                "{cell}"
            );
            let msg = reminder(path, want);
            let rem = msg
                .as_ref()
                .map(|m| vec![json!({"path": path, "owner": P, "status": want, "message": m})]);
            assert_eq!(map["reminders"], json!(rem.unwrap_or_default()), "{cell}");
            assert_eq!(map["ok"], !(check && failing), "{cell}");
        }
        let (_, text, _) = repo.pdd(&["status", "--changed", "--all"]);
        assert!(text.contains(&format!("{path} [{want}]")), "{cell}\n{text}");
    }

    // Two modules under one prompt: the group status follows the precedence
    // prompt-missing > prompt-stale > deleted > changed > prompt-changed > reconciled > current.
    for (a_kind, a_edit, b_edit, b_del, prompt_edit, a_want, b_want, group) in [
        (
            "hashless", false, true, false, false, "current", "changed", "changed",
        ),
        (
            "hashless",
            true,
            false,
            false,
            true,
            "reconciled",
            "prompt-changed",
            "prompt-changed",
        ),
        (
            "hashless", true, false, true, false, "changed", "deleted", "deleted",
        ),
        (
            "legacy-stale",
            false,
            false,
            true,
            false,
            "prompt-stale",
            "deleted",
            "prompt-stale",
        ),
        (
            "legacy-stale",
            false,
            true,
            false,
            true,
            "prompt-stale",
            "reconciled",
            "prompt-stale",
        ),
    ] {
        let cell = format!("a={a_kind}/{a_edit} b={b_edit}/{b_del} prompt={prompt_edit}");
        let repo = setup(&[a_kind, "binding"]);
        if a_edit {
            repo.write("src/a.mjs", &module(a_kind, 2));
        }
        if b_edit {
            repo.write("config/c.json", &module("binding", 2));
        }
        if b_del {
            repo.rm("config/c.json");
        }
        if prompt_edit {
            repo.write(P, &cur.replace("Current rule.", "Newer rule."));
        }
        let failing: Vec<Value> = [("config/c.json", b_want), ("src/a.mjs", a_want)]
            .into_iter()
            .filter(|(_, s)| matches!(*s, "deleted" | "prompt-stale"))
            .map(|(p, s)| json!({"path": p, "owner": P, "status": s}))
            .collect();
        let map = repo.map(
            &["status", "--changed", "--all", "--check", "--json"],
            if failing.is_empty() { 0 } else { 1 },
        );
        assert_eq!(by_path(&map, "src/a.mjs")["status"], a_want, "{cell}");
        assert_eq!(by_path(&map, "config/c.json")["status"], b_want, "{cell}");
        assert_eq!(map["prompts"][0]["status"], group, "{cell}");
        assert_eq!(map["drifted"], json!(failing), "{cell}");
        let rems: Vec<Value> = [("config/c.json", b_want), ("src/a.mjs", a_want)]
            .into_iter()
            .filter_map(|(p, s)| {
                reminder(p, s).map(|m| json!({"path": p, "owner": P, "status": s, "message": m}))
            })
            .collect();
        assert_eq!(map["reminders"], json!(rems), "{cell}");
    }
}

// ---------------------------------------------------------------- pdd owner

// ---------------------------------------------------------------- owner helpers (public API)

// ---- scenario/discovery CLI tests (merged from the core-scen fork) ----
// Ports: test/crlf-story-criteria.test.mjs (CLI E2E), test/scenario-compile-patch-null.test.mjs (CLI),
// test/polyglot-orphan-test-json.test.mjs (Go CLI E2E), test/tests-found-by-name.test.mjs (offline selection).

fn scen_put(root: &Path, rel: &str, text: &str) {
    let path = root.join(rel);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn scen_git(root: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", "t")
        .env("GIT_AUTHOR_EMAIL", "t@example.com")
        .env("GIT_COMMITTER_NAME", "t")
        .env("GIT_COMMITTER_EMAIL", "t@example.com")
        .output()
        .expect("git");
    assert!(
        out.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

/// A committed Git repo in `<tmp>/repo` with a separate `<tmp>/home`.
fn scen_repo(files: &[(&str, String)]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let repo = dir.path().join("repo");
    fs::create_dir_all(&repo).unwrap();
    fs::create_dir_all(dir.path().join("home")).unwrap();
    for (rel, text) in files {
        scen_put(&repo, rel, text);
    }
    scen_git(&repo, &["init", "-q", "-b", "main"]);
    scen_git(&repo, &["add", "-A"]);
    scen_git(&repo, &["commit", "-qm", "init"]);
    dir
}

/// Runs the real binary offline: temp HOME/state, runtime URL on a closed loopback port.
fn scen_pdd(dir: &Path, args: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(dir.join("repo"))
        .env("HOME", dir.join("home"))
        .env("PDD_STATE_DIR", dir.join("home/state"))
        .env("PDD_RUNTIME_URL", "http://127.0.0.1:9")
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_NO_SKILL_SYNC", "1")
        .output()
        .expect("run pdd");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn scen_json(dir: &Path, args: &[&str]) -> Value {
    let (code, out, err) = scen_pdd(dir, args);
    assert_eq!(code, 0, "pdd {args:?}: {out}\n{err}");
    serde_json::from_str(&out).unwrap_or_else(|e| panic!("pdd {args:?} JSON: {e}\n{out}"))
}

const SCEN_FLOW_STORY: &str = "# Greeter flow\n\n## Flow\n\n1. User opens terminal\n2. User runs greeter\n\n## Acceptance criteria  \t\n\n1. Prints hello on stdout\n   with trailing newline.\n2. Exits with code 0.\n\n## Notes\n\n1. Unrelated numbered note.\n";

fn scen_greet_test(checks: Value) -> String {
    serde_json::to_string_pretty(&json!({
        "story_path": "user_stories/g.md",
        "entry_path": "prompts/g.prompt.md",
        "steps": [{"id": "s1", "op": "cli", "input": {"argv": []}, "checks": checks}]
    }))
    .unwrap()
        + "\n"
}

// ---- `pdd prove` / `pdd product` through the real binary (ported from test/core/prove.test.mjs,
// ---- test/core/formal-verify.test.mjs and test/redteam-hardening.test.mjs).

fn prove_git(root: &Path, args: &[&str]) {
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
        "git {args:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn prove_put(root: &Path, rel: &str, content: &str) {
    let p = root.join(rel);
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(p, content).unwrap();
}

fn prove_repo(files: &[(&str, &str)]) -> (tempfile::TempDir, PathBuf) {
    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    prove_git(&root, &["init", "-q", "-b", "main"]);
    for (rel, content) in files {
        prove_put(&root, rel, content);
    }
    prove_git(&root, &["add", "-A"]);
    prove_git(&root, &["commit", "-q", "-m", "base"]);
    (tmp, root)
}

fn prove_pdd(cwd: &Path, args: &[&str], env: &[(&str, &str)]) -> (i32, String, String) {
    let home = tempfile::tempdir().unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
    cmd.args(args)
        .current_dir(cwd)
        .env("HOME", home.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_NO_SKILL_SYNC", "1")
        .env_remove("PDD_CAPABILITIES");
    for (k, v) in env {
        cmd.env(k, v);
    }
    let out = cmd.output().unwrap();
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}
