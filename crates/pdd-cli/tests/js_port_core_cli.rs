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

    // An owner list and symlinked config files fail closed.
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
fn status_check_accepts_hashless_headers_and_co_changed_branches() {
    // Test A: hashless headers are current; config and docs files are not "unowned".
    let repo = Repo::new(&[
        ("prompts/app.prompt.md", "# App\n\nOwn `src/app.mjs`.\n\n## Domain decisions\n- Return version string.\n"),
        ("prompts/rules.prompt.md", "# Rules\n\nOwn `config/rules.toml`.\n\n## Domain decisions\n- Limit is 10.\n"),
        ("src/app.mjs", "// Prompt: prompts/app.prompt.md\n\nexport function version() { return \"0.1.50\"; }\n"),
        ("config/rules.toml", "# Prompt: prompts/rules.prompt.md\n\nlimit = 10\n"),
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
    assert_eq!(by_path(&all, "config/rules.toml")["status"], "current");
    assert_eq!(by_path(&all, "config/rules.toml")["source"], "header");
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
        "# Rules\n\nOwn `config/rules.toml`.\n\n## Domain decisions\n- Limit is 20.\n",
    );
    repo.write(
        "config/rules.toml",
        "# Prompt: prompts/rules.prompt.md\n\nlimit = 20\n",
    );
    repo.commit("update code and prompts together");
    let range = format!("{base}..HEAD");
    let co = repo.map(&["status", "--from", &range, "--check", "--json"], 0);
    assert_eq!(co["drifted"], json!([]));
    assert_eq!(co["reminders"], json!([]));
    assert_eq!(by_path(&co, "src/app.mjs")["status"], "reconciled");
    assert_eq!(by_path(&co, "config/rules.toml")["status"], "reconciled");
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
            "# Flags\n\nOwn `config/flags.toml`.\n",
        ),
        (
            "config/flags.toml",
            "# Prompt: prompts/flags.prompt.md\n\nstrict = false\n",
        ),
    ]);
    repo.write("src/calc.mjs", "// Prompt: prompts/calc.prompt.md\n\nexport function sum(a, b) { return Number(a) + Number(b); }\n");
    repo.write(
        "config/flags.toml",
        "# Prompt: prompts/flags.prompt.md\n\nstrict = true\n",
    );

    let map = repo.map(&["status", "--changed", "--check", "--json"], 0);
    assert_eq!(map["drifted"], json!([]));
    let reminders = map["reminders"].as_array().unwrap();
    assert_eq!(reminders.len(), 2);
    for (path, owner) in [
        ("src/calc.mjs", "prompts/calc.prompt.md"),
        ("config/flags.toml", "prompts/flags.prompt.md"),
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
        text.contains("reminder: Verify prompts/flags.prompt.md still matches config/flags.toml"),
        "{text}"
    );

    let all = repo.map(&["status", "--changed", "--all", "--check", "--json"], 0);
    assert_eq!(by_path(&all, "src/calc.mjs")["status"], "changed");
}

#[test]
fn status_check_fails_broken_links_deleted_modules_and_stale_hashes() {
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

    // A deleted file retains its prior owner in working-tree and branch reports.
    let dangling = Repo::new(&[
        (
            "prompts/data.prompt.md",
            "# Data\n\nOwn `config/data.toml`.\n",
        ),
        (
            "config/data.toml",
            "# Prompt: prompts/data.prompt.md\n\nv = 1\n",
        ),
    ]);
    dangling.git(&["checkout", "-q", "-b", "feat/delete-owned"]);
    dangling.rm("config/data.toml");
    let map = dangling.map(&["status", "--check", "--json"], 1);
    assert_eq!(map["drifted"][0]["path"], "config/data.toml");
    assert_eq!(map["drifted"][0]["status"], "deleted");
    dangling.commit("delete owned file");
    for args in [
        &["status", "--changed", "--branch", "--check", "--json"][..],
        &["status", "--check", "--json"],
    ] {
        assert_eq!(
            dangling.map(args, 1)["drifted"][0]["status"],
            "deleted",
            "{args:?}"
        );
    }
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
    let v1 = "# Tempconv\n\nOwn `tempconv.mjs` and `config/units.toml`.\n\n## Domain decisions\n- Accept numbers.\n";
    let repo = Repo::new(&[
        ("prompts/tempconv.prompt.md", v1),
        ("tempconv.mjs", "// Generated from prompts/tempconv.prompt.md\n\nexport const toF = c => (c * 9) / 5 + 32;\n"),
        ("config/units.toml", "# Prompt: prompts/tempconv.prompt.md\n\ndefault = \"C\"\n"),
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
        format!("reminder: {}", msg("config/units.toml")),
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
            json!([msg("config/units.toml"), msg("tempconv.mjs")]),
            "{args:?}"
        );
        assert_eq!(
            map["reminders"],
            json!([reminder("config/units.toml"), reminder("tempconv.mjs")]),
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
        by_path(&partial, "config/units.toml")["status"],
        "prompt-changed"
    );
    assert_eq!(partial["reminders"], json!([reminder("config/units.toml")]));
    repo.write(
        "config/units.toml",
        "# Prompt: prompts/tempconv.prompt.md\n\ndefault = \"C\"\nstrict = true\n",
    );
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
        ("prompts/bound.prompt.md", "# Bound\n\nOwn `config/bound.toml`.\n"),
        ("config/bound.toml", "# Prompt: prompts/bound.prompt.md\n\nenabled = true\n"),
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

    // A deleted module beats prompt-changed and gives no reminder.
    repo.write(
        "prompts/bound.prompt.md",
        "# Bound\n\nOwn `config/bound.toml`.\n\nUpdated.\n",
    );
    repo.rm("config/bound.toml");
    let deleted = repo.map(&["status", "--check", "--json"], 1);
    assert_eq!(
        deleted["drifted"],
        json!([{"path": "config/bound.toml", "owner": "prompts/bound.prompt.md", "status": "deleted"}])
    );
    assert_eq!(deleted["reminders"], json!([]));
    repo.git(&[
        "checkout",
        "--",
        "prompts/bound.prompt.md",
        "config/bound.toml",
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
        "# Spec\n\nOwn `src/a.mjs` and `config/c.toml`.\n\n## Domain decisions\n- Old rule.\n";
    let cur = old.replace("Old rule.", "Current rule.");
    let module = |kind: &str, v: u8| match kind {
        "toml" => format!("# Prompt: {P}\n\nv = {v}\n"),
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
        if kind == "toml" {
            "config/c.toml"
        } else {
            "src/a.mjs"
        }
    };
    let setup = |mods: &[&str]| {
        let mut files: Vec<(String, String)> = vec![(P.to_string(), cur.clone())];
        for kind in mods {
            files.push((path_of(kind).to_string(), module(kind, 1)));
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
        ("toml", true, false, false, false, "changed"),
        ("toml", false, true, false, false, "prompt-changed"),
        ("legacy-current", false, false, false, false, "current"),
        ("legacy-stale", false, false, false, false, "prompt-stale"),
        ("legacy-stale", true, true, false, false, "prompt-stale"),
        ("toml", false, false, true, false, "deleted"),
        ("toml", false, true, true, false, "deleted"),
        ("hashless", false, false, false, true, "prompt-missing"),
        ("toml", false, false, false, true, "prompt-missing"),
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
        let repo = setup(&[a_kind, "toml"]);
        if a_edit {
            repo.write("src/a.mjs", &module(a_kind, 2));
        }
        if b_edit {
            repo.write("config/c.toml", &module("toml", 2));
        }
        if b_del {
            repo.rm("config/c.toml");
        }
        if prompt_edit {
            repo.write(P, &cur.replace("Current rule.", "Newer rule."));
        }
        let failing: Vec<Value> = [("config/c.toml", b_want), ("src/a.mjs", a_want)]
            .into_iter()
            .filter(|(_, s)| matches!(*s, "deleted" | "prompt-stale"))
            .map(|(p, s)| json!({"path": p, "owner": P, "status": s}))
            .collect();
        let map = repo.map(
            &["status", "--changed", "--all", "--check", "--json"],
            if failing.is_empty() { 0 } else { 1 },
        );
        assert_eq!(by_path(&map, "src/a.mjs")["status"], a_want, "{cell}");
        assert_eq!(by_path(&map, "config/c.toml")["status"], b_want, "{cell}");
        assert_eq!(map["prompts"][0]["status"], group, "{cell}");
        assert_eq!(map["drifted"], json!(failing), "{cell}");
        let rems: Vec<Value> = [("config/c.toml", b_want), ("src/a.mjs", a_want)]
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

#[test]
fn migrate_writes_owner_lines_preserves_preambles_and_can_be_repeated() {
    const OWNER: &str = "prompts/queue.prompt.md";
    let files = [
        ("queue.rs", "fn main() {}\n", "// Prompt: prompts/queue.prompt.md\n\nfn main() {}\n"),
        ("worker.py", "#!/usr/bin/env python3\nprint(\"ready\")\n", "#!/usr/bin/env python3\n# Prompt: prompts/queue.prompt.md\n\nprint(\"ready\")\n"),
        ("site.css", "body { margin: 0; }\n", "/* Prompt: prompts/queue.prompt.md */\n\nbody { margin: 0; }\n"),
        ("inline.css", "@charset \"UTF-8\";body{margin:0}", "@charset \"UTF-8\";\n/* Prompt: prompts/queue.prompt.md */\n\nbody{margin:0}"),
        ("service.toml", "name = \"queue\"\n", "# Prompt: prompts/queue.prompt.md\n\nname = \"queue\"\n"),
        ("queue.service", "[Service]\r\nExecStart=/bin/true\r\n", "# Prompt: prompts/queue.prompt.md\r\n\r\n[Service]\r\nExecStart=/bin/true\r\n"),
        ("queue.timer", "[Timer]\nOnBootSec=1m\n", "# Prompt: prompts/queue.prompt.md\n\n[Timer]\nOnBootSec=1m\n"),
        ("Caddyfile", ":8080 {}\n", "# Prompt: prompts/queue.prompt.md\n\n:8080 {}\n"),
        ("site.xml", "\u{FEFF}<?xml version=\"1.0\"?>\n<site />\n", "\u{FEFF}<?xml version=\"1.0\"?>\n<!-- Prompt: prompts/queue.prompt.md -->\n\n<site />\n"),
        ("doc.md", "---\ntitle: Queue\n---\n# Queue\n", "---\ntitle: Queue\n---\n<!-- Prompt: prompts/queue.prompt.md -->\n\n# Queue\n"),
        ("guide.md", "+++\ntitle = \"Queue\"\n+++\n# Queue\n", "+++\ntitle = \"Queue\"\n+++\n<!-- Prompt: prompts/queue.prompt.md -->\n\n# Queue\n"),
        ("encoded.py", "#!/usr/bin/env python3\n# coding: utf-8\nprint(1)", "#!/usr/bin/env python3\n# coding: utf-8\n# Prompt: prompts/queue.prompt.md\n\nprint(1)"),
        ("queue_linux.go", "//go:build linux\n\npackage queue\n", "//go:build linux\n\n// Prompt: prompts/queue.prompt.md\n\npackage queue\n"),
        ("retry.rs", "// Prompt: prompts/queue.prompt.md\n\nfn retry() {}\n", "// Prompt: prompts/queue.prompt.md\n\nfn retry() {}\n"),
    ];
    let repo = Repo::new(&[
        (OWNER, "# Queue\n"),
        ("settings.json", "{}\n"),
        ("rows.csv", "id,name\n"),
        ("plain.txt", "# Prompt: prompts/queue.prompt.md\n"),
    ]);
    for (path, source, _) in files {
        repo.write(path, source);
    }
    fs::set_permissions(repo.path("worker.py"), fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(repo.path("blob.rs"), b"\0\x01").unwrap();
    let modules: Vec<_> = files
        .iter()
        .map(|(path, _, _)| *path)
        .chain([
            "settings.json",
            "rows.csv",
            "plain.txt",
            "blob.rs",
            "queue.rs",
        ])
        .map(|path| json!({"module": path, "prompt": OWNER}))
        .collect();
    let list = json!({"schema_version": "pdd.bindings.v1", "modules": modules});
    repo.write("pdd-bindings.json", &list.to_string());
    fs::create_dir(repo.path("subdir")).unwrap();

    for args in [
        &["owner", "../queue.rs", "--json"][..],
        &["status", "--json"],
        &["test", "--affected", "--files"],
    ] {
        assert_eq!(
            repo.pdd_in(&repo.path("subdir"), args),
            (
                2,
                String::new(),
                "This repo uses the old owner list. Run `pdd migrate` once.\n".to_string()
            )
        );
    }

    assert_eq!(
        repo.pdd_in(&repo.path("subdir"), &["migrate"]),
        (
            0,
            "Unowned: blob.rs\nUnowned: plain.txt\nUnowned: rows.csv\nUnowned: settings.json\n"
                .into(),
            String::new()
        )
    );
    assert!(!repo.path("pdd-bindings.json").exists());
    assert_eq!(
        fs::read_to_string(repo.path("settings.json")).unwrap(),
        "{}\n"
    );
    assert_eq!(
        fs::read_to_string(repo.path("rows.csv")).unwrap(),
        "id,name\n"
    );
    assert_eq!(
        fs::read_to_string(repo.path("plain.txt")).unwrap(),
        "# Prompt: prompts/queue.prompt.md\n"
    );
    assert_eq!(fs::read(repo.path("blob.rs")).unwrap(), b"\0\x01");
    assert_eq!(
        fs::metadata(repo.path("worker.py"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o755
    );

    for (path, _, expected) in files {
        assert_eq!(
            fs::read_to_string(repo.path(path)).unwrap(),
            expected,
            "{path}"
        );
        let (code, out, err) = repo.pdd(&["owner", path]);
        assert_eq!(
            (code, out, err),
            (0, format!("{path}: {OWNER} (header)\n"), String::new())
        );
    }
    for path in ["settings.json", "plain.txt", "rows.csv", "blob.rs"] {
        let (code, out, err) = repo.pdd(&["owner", path]);
        assert_eq!(
            (code, out, err),
            (0, format!("{path}: no owner\n"), String::new())
        );
    }
    let after = repo.git(&["status", "--porcelain", "--untracked-files=all"]);
    assert_eq!(
        repo.pdd(&["migrate"]),
        (0, "No pdd-bindings.json found.\n".into(), String::new())
    );
    assert_eq!(
        repo.git(&["status", "--porcelain", "--untracked-files=all"]),
        after
    );
    for (path, _, expected) in files {
        assert_eq!(
            fs::read_to_string(repo.path(path)).unwrap(),
            expected,
            "{path}"
        );
    }
    repo.commit("save owner lines");
    repo.write(OWNER, "# Queue\n\nSort by arrival time.\n");
    let status = repo.map(&["status", "--changed", "--json"], 0);
    for path in [
        "site.css",
        "service.toml",
        "queue.service",
        "Caddyfile",
        "doc.md",
    ] {
        assert_eq!(by_path(&status, path)["status"], "prompt-changed", "{path}");
    }
}

#[test]
fn migrate_keeps_the_list_and_leaves_files_untouched_after_validation_errors() {
    let repo = Repo::new(&[
        ("prompts/queue.prompt.md", "# Queue\n"),
        ("a.rs", "fn main() {}\n"),
        ("conflict.rs", "// Prompt: prompts/other.prompt.md\n"),
    ]);
    repo.link("a.rs", "link.rs");

    for (list, expected) in [
        (
            "{not-json".to_string(),
            "Invalid owner list: pdd-bindings.json.",
        ),
        (
            migration_list_with("conflict.rs"),
            "Conflicting owners for conflict.rs.",
        ),
        (
            migration_list_with("link.rs"),
            "Cannot read owned file: link.rs.",
        ),
        (
            migration_list_with("../outside.rs"),
            "The owner list contains an unsafe module path.",
        ),
    ] {
        repo.write("pdd-bindings.json", &list);
        assert_eq!(
            repo.pdd(&["migrate"]),
            (2, String::new(), format!("{expected}\n"))
        );
        assert_eq!(
            fs::read_to_string(repo.path("a.rs")).unwrap(),
            "fn main() {}\n"
        );
        assert_eq!(
            fs::read_to_string(repo.path("pdd-bindings.json")).unwrap(),
            list
        );
    }
}

#[test]
fn migrate_preserves_long_v1_context_and_interleaved_checks() {
    let path = "tests/orders.json";
    let original = json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "story_path": "user_stories/orders.md",
        "criteria": [
            {"id": "AC1", "text": "Return the order status."},
            {"id": "AC2", "text": "Store the order total."}
        ],
        "initial_world": {"orders": {}, "clock": {"now": "2030-01-01T00:00:00Z"}},
        "simulation": {"clock.now": {"action": "clock.now", "result_template": {"now": null}, "result_value_pointer": "/now"}, "orders.write": {"action": "world.write", "world_pointer": "/orders", "result_template": {"ok": true}, "result_value_pointer": "/ok"}},
        "context": ["notes/menu.md"],
        "steps": [
            {
                "step_id": "first-order", "entry_path": "prompts/orders.prompt.md", "operation": "place",
                "input": {"id": 1, "total": 7},
                "checks": [
                    {"criterion_id": "AC1", "target": "result", "path": "/status", "op": "equals", "value": "placed"},
                    {"criterion_id": "AC2", "target": "world", "path": "/orders/1/total", "op": "equals", "value": 7},
                    {"criterion_id": "AC1", "target": "result", "path": "/message", "op": "equals", "value": "Order 1, placed."},
                    {"criterion_id": "AC2", "target": "calls", "path": "/resources/orders-clock-now", "op": "equals", "value": 1}
                ]
            },
            {
                "step_id": "second-order", "entry_path": "prompts/orders.prompt.md", "operation": "place",
                "input": {"id": 2, "total": 9},
                "checks": [
                    {"criterion_id": "AC2", "target": "world", "path": "/orders/2/total", "op": "equals", "value": 9}
                ]
            }
        ]
    });
    let repo = Repo::new(&[
        ("prompts/orders.prompt.md", "# Orders\n\n## Operations\n\n- `place`: Places an order.\n"),
        ("user_stories/orders.md", "# Orders\n\nAs a cook, I want incoming orders tracked, so that I can prepare them.\n\n## Acceptance criteria\n\n1. Return the order status.\n2. Store the order total.\n"),
        ("notes/menu.md", "# Menu\n"),
        (path, &original.to_string()),
    ]);
    let (code, out, err) = repo.pdd(&["lint", "--json"]);
    assert_eq!(code, 0, "{out}{err}");
    let (code, out, err) = repo.pdd(&["migrate"]);
    assert_eq!(code, 0, "{out}{err}");
    let text = fs::read_to_string(repo.path(path)).unwrap();
    let converted: Value = serde_json::from_str(&text).unwrap();
    for key in ["context", "initial_world", "simulation"] {
        assert_eq!(converted[key], original[key], "{key}");
    }
    for key in ["schema_version", "story_path", "criteria"] {
        assert!(converted.get(key).is_none(), "{key}");
    }
    let before = original["steps"].as_array().unwrap();
    let after = converted["steps"].as_array().unwrap();
    assert_eq!(before.len(), after.len());
    for (before, after) in before.iter().zip(after) {
        for key in ["step_id", "entry_path", "operation", "input"] {
            assert_eq!(after[key], before[key], "{key}");
        }
    }
    assert_eq!(
        after[0]["checks"],
        json!({
            "return-the-order": [
                ["result", "/status", "=", "placed"],
                ["result", "/message", "=", "Order 1, placed."]
            ],
            "store-the-order": [
                ["world", "/orders/1/total", "=", 7],
                {"target": "calls", "path": "/resources/orders-clock-now", "op": "equals", "value": 1}
            ]
        })
    );
    assert!(
        text.contains(r#"["result", "/message", "=", "Order 1, placed."]"#),
        "{text}"
    );
    let (code, out, err) = repo.pdd(&["lint", "--json"]);
    assert_eq!(code, 0, "{out}{err}");
    repo.commit("migrated");
    assert_eq!(repo.code(&["migrate"]), 0);
    assert!(repo.git(&["status", "--porcelain"]).is_empty());
}

#[test]
fn migrate_names_unfinished_stories_and_converts_their_valid_tests() {
    let draft_story = "user_stories/draft.md";
    let ready_story = "user_stories/ready.md";
    let draft_test = "tests/draft.json";
    let ready_test = "tests/ready.json";
    let repo = Repo::new(&[
        ("prompts/tickets.prompt.md", "# Tickets\n\n## Operations\n\n- `print`: Prints a ticket.\n"),
        (draft_story, "# Draft ticket\n\nAs a clerk, I want a draft ticket, so that I can check its details.\n\n## Acceptance criteria\n\n1. Print the title.\n2. Print the date.\n3. Print the total.\n"),
        (ready_story, "# Ready ticket\n\nAs a clerk, I want a ready ticket, so that I can send it.\n\n## Acceptance criteria\n\n1. Print the ticket.\n"),
        (draft_test, r#"{"entry_path":"prompts/tickets.prompt.md","steps":[{"op":"print","checks":{"1":[["result","/title","=","Draft"]]}}]}"#),
        (ready_test, r#"{"entry_path":"prompts/tickets.prompt.md","steps":[{"op":"print","checks":{"1":[["result","/title","=","Ready"]]}}]}"#),
    ]);
    let (code, out, err) = repo.pdd(&["migrate"]);
    assert_eq!(code, 0, "{out}{err}");
    let draft = fs::read_to_string(repo.path(draft_story)).unwrap();
    for line in [
        "1. **print-the-title** Print the title.",
        "2. **print-the-date** Print the date.",
        "3. **print-the-total** Print the total.",
    ] {
        assert!(draft.contains(line), "{draft}");
    }
    assert!(fs::read_to_string(repo.path(ready_story))
        .unwrap()
        .contains("1. **print-the-ticket** Print the ticket."));
    for (path, name) in [
        (draft_test, "print-the-title"),
        (ready_test, "print-the-ticket"),
    ] {
        let doc: Value =
            serde_json::from_str(&fs::read_to_string(repo.path(path)).unwrap()).unwrap();
        let checks = doc["steps"][0]["checks"].as_object().unwrap();
        assert_eq!(
            checks.keys().map(String::as_str).collect::<Vec<_>>(),
            [name]
        );
    }
    let (code, out, err) = repo.pdd(&["lint", "--json"]);
    assert_eq!(code, 1, "{out}{err}");
    let lint: Value = serde_json::from_str(&out).unwrap();
    let findings = lint["findings"].as_array().unwrap();
    assert_eq!(findings.len(), 1, "{out}");
    assert_eq!(findings[0]["code"], "unchecked-criteria");
    assert_eq!(findings[0]["path"], draft_story);
    repo.commit("migrated");
    assert_eq!(repo.code(&["migrate"]), 0);
    assert!(repo.git(&["status", "--porcelain"]).is_empty());
}

#[test]
fn migrate_validates_named_companions_when_finishing_a_partially_named_story() {
    let story = "user_stories/tickets.md";
    let test = "tests/tickets.json";
    let valid_test = r#"{"entry_path":"prompts/tickets.prompt.md","steps":[{"op":"print","checks":{"print-title":[["result","/title","=","Draft"]]}}]}"#;
    let original_story = "# Ticket\n\nAs a clerk, I want a printed ticket, so that I can send it.\n\n## Acceptance criteria\n\n1. **print-title** Print the title.\n2. Print the date.\n";
    let repo = Repo::new(&[
        (
            "prompts/tickets.prompt.md",
            "# Tickets\n\n## Operations\n\n- `print`: Prints a ticket.\n",
        ),
        (story, original_story),
        (test, valid_test),
        (
            "tests/tickets.date.json",
            r#"{"entry_path":"prompts/tickets.prompt.md","check_exemptions":[{"criterion_id":"AC1","reason":"Verified manually."}],"steps":[{"op":"print","checks":{"2":[["result","/date","=","2030-01-01"]]}}]}"#,
        ),
    ]);
    for (source, diagnostic) in [
        ("{".to_string(), "invalid JSON"),
        (
            valid_test.replace("print-title", "stale-name"),
            "no criterion named \"stale-name\"",
        ),
        (
            valid_test.replace("print-title", "print-the-date"),
            "a name the Story did not declare",
        ),
    ] {
        repo.write(test, &source);
        let (code, out, err) = repo.pdd(&["migrate"]);
        assert_eq!(code, 2, "{out}{err}");
        assert!(err.contains(diagnostic), "{err}");
        assert_eq!(
            fs::read_to_string(repo.path(story)).unwrap(),
            original_story
        );
        assert_eq!(fs::read_to_string(repo.path(test)).unwrap(), source);
    }
    repo.write(test, valid_test);
    let (code, out, err) = repo.pdd(&["migrate"]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(fs::read_to_string(repo.path(story))
        .unwrap()
        .contains("2. **print-the-date** Print the date."));
    assert_eq!(fs::read_to_string(repo.path(test)).unwrap(), valid_test);
    let (code, out, err) = repo.pdd(&["lint", "--json"]);
    assert_eq!(code, 0, "{out}{err}");
}

#[test]
fn migrate_refuses_to_remove_coverage_provided_only_by_a_legacy_exemption() {
    let story = "user_stories/tickets.md";
    let test = "tests/tickets.json";
    let scenario = json!({
        "entry_path": "prompts/tickets.prompt.md",
        "check_exemptions": [{"criterion_id": "AC2", "reason": "Verified manually."}],
        "steps": [{"op": "print", "checks": {"1": [["result", "/title", "=", "Draft"]]}}]
    });
    let repo = Repo::new(&[
        ("prompts/tickets.prompt.md", "# Tickets\n\n## Operations\n\n- `print`: Prints a ticket.\n"),
        (story, "# Ticket\n\nAs a clerk, I want a printed ticket, so that I can send it.\n\n## Acceptance criteria\n\n1. Print the title.\n2. Print the date.\n3. Print the total.\n"),
        (test, &scenario.to_string()),
    ]);
    let (code, out, err) = repo.pdd(&["migrate"]);
    assert_eq!(code, 2, "{out}{err}");
    assert!(err.contains("has uncovered criteria: AC2."), "{err}");
    assert!(repo.git(&["status", "--porcelain"]).is_empty());
}

fn migration_list_with(second_module: &str) -> String {
    json!({
        "schema_version": "pdd.bindings.v1",
        "modules": [
            {"module": "a.rs", "prompt": "prompts/queue.prompt.md"},
            {"module": second_module, "prompt": "prompts/queue.prompt.md"},
        ],
    })
    .to_string()
}

#[test]
fn migrate_isolates_bad_calls_and_skips_fixture_projects() {
    let scenario: Value = serde_json::from_str(include_str!(
        "../../../test/runtime/owner-migrate.groups.json"
    ))
    .unwrap();
    let files = scenario["initial_world"]["files"].as_object().unwrap();
    let mut inputs: Vec<_> = files
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str().unwrap()))
        .collect();
    let fixture = "test/fixtures/nested/user_stories/demo.md";
    let source = "# Demo\n\n## Acceptance criteria\n\n1. Keep me.\n";
    inputs.extend([
        (fixture, source),
        ("test/fixtures/nested/tests/demo.json", "{}"),
        ("test/fixtures/nested/prompts/demo.prompt.md", "# Demo\n"),
    ]);
    let repo = Repo::new(&inputs);
    let (code, out, err) = repo.pdd(&["migrate"]);
    assert_eq!(code, 2, "{out}{err}");
    assert!(err.contains("tests/broken.json"), "{err}");
    for path in [
        "pdd-bindings.json",
        "user_stories/broken.md",
        "tests/broken.json",
    ] {
        assert_eq!(fs::read_to_string(repo.path(path)).unwrap(), files[path]);
    }
    assert_eq!(fs::read_to_string(repo.path(fixture)).unwrap(), source);
    assert!(fs::read_to_string(repo.path("user_stories/echo.md"))
        .unwrap()
        .contains("**return-red**"));
    assert!(fs::read_to_string(repo.path("tests/echo.json"))
        .unwrap()
        .contains("return-red"));
}

#[test]
fn migrate_preserves_story_markup_and_pure_long_v1_links() {
    let doc = json!({"schema_version":"prompt-runtime.program-scenario.v1","story_path":"user_stories/demo.md","initial_world":{},"criteria":[{"id":"AC1","text":"Return red."}],"steps":[{"step_id":"red","operation":"echo","entry_path":"prompts/demo.prompt.md","input":{},"checks":[{"criterion_id":"AC1","target":"result","path":"/label","op":"equals","value":"red"}]}]});
    for marker in ["-", "*", "+", "1."] {
        let source=format!("\u{feff}---\r\ntitle: Demo\r\n---\r\n# Demo\r\n\r\n### Acceptance criteria\r\n\r\n{marker} Return red.\r\n\r\n## Examples\r\n1. Leave this alone.\r\n");
        let repo = Repo::new(&[
            ("user_stories/demo.md", &source),
            ("tests/demo.json", &doc.to_string()),
            (
                "prompts/demo.prompt.md",
                "# Demo\n\n### `echo`\n\nReturn red.\n",
            ),
        ]);
        let (code, out, err) = repo.pdd(&["migrate"]);
        assert_eq!(code, 0, "{out}{err}");
        assert_eq!(
            fs::read_to_string(repo.path("user_stories/demo.md")).unwrap(),
            source.replace("Return red.", "**return-red** Return red.")
        );
        let saved: Value =
            serde_json::from_str(&fs::read_to_string(repo.path("tests/demo.json")).unwrap())
                .unwrap();
        assert_eq!(saved["steps"][0]["checks"]["return-red"][0][3], "red");
        assert_eq!(repo.pdd(&["migrate"]).0, 0);
    }
}

#[test]
fn retired_binding_flag_directs_authors_to_migrate() {
    let (code, _, err) = Repo::new(&[]).pdd(&["test", "--bind-criteria"]);
    assert_eq!(code, 2);
    assert!(
        err.contains("--bind-criteria was removed. Run pdd migrate instead."),
        "{err}"
    );
}

#[test]
fn story_apply_failure_preserves_owner_list_and_concurrent_edit() {
    use pdd_core::{
        discovery::story_migrate,
        ownership::migrate::{migrate_with_stories, MigrationError},
    };
    let list = r#"{"schema_version":"pdd.bindings.v1","modules":[]}"#;
    let story = "user_stories/edit.md";
    let repo = Repo::new(&[
        ("pdd-bindings.json", list),
        (story, "# Edit\n\n## Acceptance criteria\n\n1. Save.\n"),
    ]);
    let plan = story_migrate::prepare(&repo.root()).unwrap();
    repo.write(story, "concurrent edit");
    let result = migrate_with_stories(&repo.root(), || plan.apply(&repo.root()));
    assert!(matches!(result, Err(MigrationError::Write(_))));
    assert_eq!(
        fs::read_to_string(repo.path(story)).unwrap(),
        "concurrent edit"
    );
    assert_eq!(
        fs::read_to_string(repo.path("pdd-bindings.json")).unwrap(),
        list
    );
}

#[test]
fn duplicate_companions_block_owner_removal_even_for_named_stories() {
    let list = r#"{"schema_version":"pdd.bindings.v1","modules":[]}"#;
    let repo = Repo::new(&[
        ("pdd-bindings.json", list),
        (
            "user_stories/demo.md",
            "# Demo\n\n## Acceptance criteria\n\n1. **keep** Keep.\n",
        ),
        ("test/demo.json", "{}"),
        ("tests/demo.json", "{}"),
    ]);
    let (code, _, err) = repo.pdd(&["migrate"]);
    assert_eq!(code, 2, "{err}");
    assert!(err.contains("2 files named demo.json"), "{err}");
    assert_eq!(
        fs::read_to_string(repo.path("pdd-bindings.json")).unwrap(),
        list
    );
}
