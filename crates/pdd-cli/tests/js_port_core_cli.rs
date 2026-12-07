//! Ports of the JS `pdd status --changed/--check` and `pdd owner` tests
//! (test/update-sync*.test.mjs, test/file-owner.test.mjs) to the Rust CLI, plus the
//! binary-level parts of the scenario/discovery and prove ports.
//! Each test drives the real `pdd` binary in a temp Git repo with a temp HOME,
//! or calls the public `pdd_core` API for pure helpers.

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

#[test]
fn owner_prints_text_and_json_and_refuses_paths_outside_the_repo() {
    let repo = Repo::new(&[
        ("prompts/a.prompt.md", "# A\n\nOwn `src/a.mjs`.\n"),
        ("prompts/b.prompt.md", "# B\n"),
        (
            "src/b.mjs",
            "#!/usr/bin/env node\n// Generated from prompts/b.prompt.md.\n",
        ),
        ("src/a.mjs", "export {};\n"),
    ]);
    let (code, out, err) = repo.pdd(&["owner", "src/b.mjs", "src/a.mjs", "docs/none.md"]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(
        out,
        "src/b.mjs: prompts/b.prompt.md (header)\n\
         src/a.mjs: no owner\n  named only in the opening sentence of prompts/a.prompt.md; add a // Prompt: header or a pdd-bindings.json entry\n\
         docs/none.md: no owner\n"
    );

    let (code, out, err) = repo.pdd_in(&repo.path("src"), &["owner", "b.mjs", "--json"]);
    assert_eq!(code, 0, "{err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(doc["schema_version"], "pdd.owner.v1");
    let row = &doc["files"][0];
    assert_eq!(row["path"], "src/b.mjs");
    assert_eq!(row["owners"], json!(["prompts/b.prompt.md"]));
    assert_eq!(row["source"], "header");
    assert_eq!(row["certain"], true);
    assert_eq!(
        row["headers"],
        json!([{"prompt": "prompts/b.prompt.md", "sha256": null, "expected": prompt_header_hash("# B\n"), "state": "none", "legacy": false}])
    );

    let outside_file = std::env::temp_dir().join("x.mjs");
    let outside_file = outside_file.to_str().unwrap();
    for bad in ["../outside.mjs", ".", outside_file] {
        let (code, out, err) = repo.pdd(&["owner", bad]);
        assert_eq!(code, 2, "{bad}");
        assert_eq!(out, "");
        assert_eq!(
            err,
            format!("{bad} is not a file path inside this repository.\n")
        );
    }
    assert_eq!(repo.code(&["owner"]), 2, "PATH is required");
    let non_git = tempfile::tempdir().unwrap();
    let (code, out, err) = repo.pdd_in(non_git.path(), &["owner", "x.mjs"]);
    assert_eq!((code, out.as_str()), (2, ""));
    assert!(
        err.contains("pdd owner needs a Git repository") && err.contains("git init"),
        "{err}"
    );
}

#[test]
fn owner_only_bindings_and_headers_own_files_and_other_matches_are_advisory_notes() {
    let prose = |names: &str| {
        format!("named only in the opening sentence of {names}; add a // Prompt: header or a pdd-bindings.json entry")
    };
    let mut files: Vec<(String, String)> = ["a", "b", "c"]
        .iter()
        .map(|n| {
            (
                format!("prompts/{n}.prompt.md"),
                format!("# {n}\n\nOwn `src/{n}.mjs` and `src/shared.mjs`.\n"),
            )
        })
        .collect();
    let binding_doc = json!({"schema_version": "pdd.bindings.v1", "modules": [
        {"module": "src/bound.mjs", "stories": ["user_stories/s.md"], "prompt": "prompts/a.prompt.md"},
        {"module": "src/both.mjs", "stories": ["user_stories/s.md"], "prompt": "prompts/a.prompt.md"},
        {"module": "src/unbound.mjs", "stories": ["user_stories/s.md"], "reason": "device", "port_attempt": "tried"},
        {"module": "src/gone.mjs", "stories": ["user_stories/s.md"], "prompt": "prompts/gone.prompt.md"},
        "junk"
    ]});
    for (p, t) in [
        ("pdd-bindings.json", binding_doc.to_string()),
        (
            "src/b.mjs",
            "// Generated from prompts/b.prompt.md.\n".into(),
        ),
        (
            "src/both.mjs",
            "// Generated from prompts/b.prompt.md.\n// Generated from prompts/a.prompt.md.\n"
                .into(),
        ),
        (
            "src/two.mjs",
            "// Generated from prompts/c.prompt.md.\n# Generated from prompts/b.prompt.md.\n"
                .into(),
        ),
        (
            "src/dangling.mjs",
            "// Generated from prompts/none.prompt.md.\n".into(),
        ),
        (
            "prompts/cli/verify-token.prompt.md",
            "# Verify token\n\nChecks bearer tokens.\n".into(),
        ),
        (
            "src/verify-token.mjs",
            "export const verifyToken = () => true;\n".into(),
        ),
        ("prompts/index.prompt.md", "# Index\n".into()),
        ("src/x/index.mjs", "export const a = 1;\n".into()),
        ("src/y/index.mjs", "export const b = 2;\n".into()),
    ] {
        files.push((p.to_string(), t));
    }
    let refs: Vec<(&str, &str)> = files
        .iter()
        .map(|(a, b)| (a.as_str(), b.as_str()))
        .collect();
    let repo = Repo::new(&refs);

    let row = |path: &str, owners: &[&str], source: Option<&str>, certain: bool, note: &str| json!({"path": path, "owner": owners.first(), "owners": owners, "source": source, "certain": certain, "note": note});
    let query = [
        "src/bound.mjs",
        "src/b.mjs",
        "src/both.mjs",
        "src/two.mjs",
        "src/a.mjs",
        "src/shared.mjs",
        "src/dangling.mjs",
        "src/gone.mjs",
        "src/unbound.mjs",
        "docs/x.md",
        "src/b.mjs",
        "src/verify-token.mjs",
        "src/x/index.mjs",
    ];
    let mut args = vec!["owner", "--json"];
    args.extend(query);
    let (code, out, err) = repo.pdd(&args);
    assert_eq!(code, 0, "{err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    let got: Vec<Value> = doc["files"]
        .as_array()
        .unwrap()
        .iter()
        .map(|f| {
            let mut f = f.clone();
            f.as_object_mut().unwrap().remove("headers");
            f
        })
        .collect();
    let not_visible = |p: &str| format!("names {p}, which is not a Git-visible prompt");
    assert_eq!(
        got,
        vec![
            row("src/bound.mjs", &["prompts/a.prompt.md"], Some("binding"), true, ""),
            row("src/b.mjs", &["prompts/b.prompt.md"], Some("header"), true, ""),
            row("src/both.mjs", &["prompts/a.prompt.md", "prompts/b.prompt.md"], Some("binding"), true, ""),
            row("src/two.mjs", &["prompts/c.prompt.md", "prompts/b.prompt.md"], Some("header"), true, ""),
            row("src/a.mjs", &[], None, true, &prose("prompts/a.prompt.md")),
            row("src/shared.mjs", &[], None, true, &prose("prompts/a.prompt.md, prompts/b.prompt.md, prompts/c.prompt.md")),
            row("src/dangling.mjs", &["prompts/none.prompt.md"], Some("header"), false, &not_visible("prompts/none.prompt.md")),
            row("src/gone.mjs", &["prompts/gone.prompt.md"], Some("binding"), false, &not_visible("prompts/gone.prompt.md")),
            row("src/unbound.mjs", &[], Some("binding"), true, "pdd-bindings.json declares it with no prompt"),
            row("docs/x.md", &[], None, true, ""),
            row("src/verify-token.mjs", &[], None, true, "matched by file name to prompts/cli/verify-token.prompt.md; add a // Prompt: header or a pdd-bindings.json entry"),
            row("src/x/index.mjs", &[], None, true, ""),
        ]
    );

    // Unreadable or wrong-schema bindings make unowned rows uncertain; header owners stay certain.
    for bad in [
        "{".to_string(),
        json!({"schema_version": "pdd.bindings.v2", "modules": []}).to_string(),
        json!({"schema_version": "pdd.bindings.v1"}).to_string(),
    ] {
        repo.write("pdd-bindings.json", &bad);
        let (_, out, _) = repo.pdd(&["owner", "--json", "docs/x.md", "src/b.mjs"]);
        let doc: Value = serde_json::from_str(&out).unwrap();
        assert_eq!(doc["files"][0]["certain"], false, "{bad}");
        assert_eq!(
            doc["files"][0]["note"],
            "pdd-bindings.json could not be read, so a binding may be missing",
            "{bad}"
        );
        assert_eq!(doc["files"][1]["source"], "header", "{bad}");
        assert_eq!(doc["files"][1]["certain"], true, "{bad}");
    }
}

#[test]
fn owner_reads_headers_in_first_4kib_and_refuses_oversized_or_ignored_bindings() {
    let cut = "// Generated from prompts/cut-header.prompt.md";
    let repo = Repo::new(&[
        ("pdd-bindings.json", &bindings(&[("src/bound.mjs", "prompts/bound.prompt.md")])),
        ("prompts/bound.prompt.md", "# Bound\n"),
        ("prompts/late.prompt.md", "# Late\n"),
        ("src/late.mjs", &format!("{}// Generated from prompts/late.prompt.md (sha256: {HEX}).\nexport const x = 1;\n", "// license\n".repeat(11))),
        ("src/bound.mjs", "export {};\n"),
        ("prompts/cut-header.prompt.md", "# Cut\n"),
        ("src/cut.mjs", &format!("{}\n{cut} (sha256: {HEX}).\n", " ".repeat(4096 - cut.len() - 1))),
    ]);
    let summary = |repo: &Repo, paths: &[&str]| -> Vec<(Value, Value, Value)> {
        let mut args = vec!["owner", "--json"];
        args.extend(paths);
        let (_, out, _) = repo.pdd(&args);
        let doc: Value = serde_json::from_str(&out).unwrap();
        doc["files"]
            .as_array()
            .unwrap()
            .iter()
            .map(|f| (f["path"].clone(), f["owner"].clone(), f["certain"].clone()))
            .collect()
    };
    assert_eq!(
        summary(&repo, &["src/late.mjs", "src/bound.mjs", "src/cut.mjs"]),
        vec![
            (
                json!("src/late.mjs"),
                json!("prompts/late.prompt.md"),
                json!(true)
            ),
            (
                json!("src/bound.mjs"),
                json!("prompts/bound.prompt.md"),
                json!(true)
            ),
            (json!("src/cut.mjs"), Value::Null, json!(true)),
        ]
    );

    // pdd-bindings.json over 64 KiB is not read: unowned rows become uncertain.
    let padded = format!("{}{}", bindings(&[]), " ".repeat(65 * 1024));
    repo.write("pdd-bindings.json", &padded);
    let (_, out, _) = repo.pdd(&["owner", "--json", "README.md"]);
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(doc["files"][0]["certain"], false);
    assert!(doc["files"][0]["note"]
        .as_str()
        .unwrap()
        .contains("pdd-bindings.json could not be read"));

    // A gitignored pdd-bindings.json does not count.
    let ignored = Repo::new(&[
        (".gitignore", "pdd-bindings.json\n"),
        (
            "pdd-bindings.json",
            &bindings(&[("src/a.mjs", "prompts/a.prompt.md")]),
        ),
        ("prompts/a.prompt.md", "# A\n"),
        ("src/a.mjs", "export {};\n"),
    ]);
    assert_eq!(summary(&ignored, &["src/a.mjs"])[0].1, Value::Null);
    assert!(
        find_owners(&ignored.root(), &["src/a.mjs".to_string()], None).files()[0]
            .owner()
            .is_none()
    );
}

#[test]
fn owner_shows_each_header_hash_that_is_not_current() {
    let prompt = "# A\n\nOwn `src/a.mjs`.\n";
    let hash = prompt_header_hash(prompt);
    let repo = Repo::new(&[
        ("prompts/a.prompt.md", prompt),
        (
            "src/ok.mjs",
            &format!("// Prompt: prompts/a.prompt.md sha256={hash}\n"),
        ),
        (
            "src/stale.mjs",
            &format!("// Generated from prompts/a.prompt.md (sha256: {HEX}).\n"),
        ),
        ("src/bare.mjs", "// Prompt: prompts/a.prompt.md\n"),
        (
            "src/gone.mjs",
            &format!("// Generated from prompts/gone.prompt.md (sha256: {HEX}).\n"),
        ),
    ]);
    let (code, out, err) = repo.pdd(&[
        "owner",
        "src/ok.mjs",
        "src/stale.mjs",
        "src/bare.mjs",
        "src/gone.mjs",
    ]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(
        out,
        format!(
            "src/ok.mjs: prompts/a.prompt.md (header)\n\
             src/stale.mjs: prompts/a.prompt.md (header)\n  prompts/a.prompt.md header hash is stale ({HEX}); current is {hash}\n\
             src/bare.mjs: prompts/a.prompt.md (header)\n\
             src/gone.mjs: prompts/gone.prompt.md (header, not certain: treat as owned)\n  names prompts/gone.prompt.md, which is not a Git-visible prompt\n"
        )
    );
    let (_, out, _) = repo.pdd(&["owner", "src/stale.mjs", "--json"]);
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(
        doc["files"][0]["headers"],
        json!([{"prompt": "prompts/a.prompt.md", "sha256": HEX, "expected": hash, "state": "stale", "legacy": false}])
    );
}

#[test]
fn owner_flags_test_prompts_and_test_file_claims_without_following_symlinks() {
    for (path, want) in [
        ("prompts/tests/foo.prompt.md", true),
        ("prompts/foo.test.prompt.md", true),
        ("test/foo.prompt.md", true),
        ("test/fixtures/foo.prompt.md", false),
        ("prompts/cli/foo.prompt.md", false),
    ] {
        assert_eq!(is_test_prompt_path(path), want, "{path}");
    }
    for bad in [
        "../outside.test.mjs",
        "/tmp/secret.test.mjs",
        "test/../../outside.mjs",
        ".git/hooks/pre-commit.test.sh",
        "prompts/foo.prompt.md",
        "",
    ] {
        assert!(!is_test_owned_path(bad), "{bad}");
    }
    assert!(is_test_owned_path("test/ok.test.mjs"));

    let repo = Repo::new(&[
        ("pdd-bindings.json", &json!({"schema_version": "pdd.bindings.v1", "modules": [
            {"module": "test/bound.e2e.mjs", "stories": ["user_stories/s.md"], "prompt": "prompts/bound.prompt.md"},
            {"module": "test/mixed.test.mjs", "stories": ["user_stories/s.md"], "prompt": "prompts/tests/bad.prompt.md"}
        ]}).to_string()),
        ("prompts/prod.prompt.md", "# Prod\n\nOwn `src/prod.mjs`.\n"),
        ("prompts/clean.prompt.md", "# Clean\n\nOwn `src/clean.mjs`.\n"),
        ("prompts/bound.prompt.md", "# Bound test\n\nVerify suite.\n"),
        ("prompts/header.prompt.md", "# Header test\n\nVerify suite.\n"),
        ("prompts/prose.prompt.md", "# Prose test\n\nOwn `src/unit.test.mjs`.\n"),
        ("prompts/tests/bad.prompt.md", "# Bad test prompt\n"),
        ("src/prod.mjs", "// Prompt: prompts/prod.prompt.md\n"),
        ("test/bound.e2e.mjs", "export {};\n"),
        ("tests/header.mjs", "// Prompt: prompts/header.prompt.md\n"),
        ("test/mixed.test.mjs", "// Prompt: prompts/prod.prompt.md\n"),
        ("src/unit.test.mjs", "export {};\n"),
    ]);
    let (code, _, err) = repo.pdd(&["owner", "src/prod.mjs"]);
    assert_eq!((code, err.as_str()), (0, ""));
    let (code, _, err) = repo.pdd(&["owner", "test/bound.e2e.mjs", "tests/header.mjs"]);
    assert_eq!(code, 0);
    for want in [
        "Warning: misplaced prompt owner: test/bound.e2e.mjs is claimed by prompts/bound.prompt.md (binding)",
        "Warning: misplaced prompt owner: tests/header.mjs is claimed by prompts/header.prompt.md (header)",
    ] {
        assert!(err.contains(want), "{want}\n{err}");
    }
    let (code, _, err) = repo.pdd(&["owner", "prompts/tests/bad.prompt.md"]);
    assert_eq!(code, 1);
    assert!(
        err.contains("Error: misplaced test prompt: prompts/tests/bad.prompt.md"),
        "{err}"
    );

    // Mixed owners on one test file give both diagnostics.
    let mixed = find_test_prompt_violations(
        &repo.root(),
        &[],
        &["test/mixed.test.mjs".to_string()],
        false,
    );
    assert!(!mixed.ok());
    assert_eq!(mixed.violations().len(), 2);
    for prompt in ["prompts/tests/bad.prompt.md", "prompts/prod.prompt.md"] {
        assert!(
            mixed
                .violations()
                .iter()
                .any(|v| v.message().contains(prompt)),
            "{prompt}"
        );
    }

    // Prose mentions of test files only warn.
    let (code, _, err) = repo.pdd(&[
        "owner",
        "prompts/prose.prompt.md",
        "prompts/clean.prompt.md",
    ]);
    assert_eq!(code, 0);
    assert_eq!(err, "Warning: misplaced prompt owner: prompts/prose.prompt.md claims src/unit.test.mjs. Prompts own production modules, not test files.\n");
    let prose = find_test_prompt_violations(
        &repo.root(),
        &["prompts/prose.prompt.md".to_string()],
        &[],
        false,
    );
    assert!(prose.ok() && prose.violations().is_empty());

    // Out-of-repo, ignored and symlinked test claims are named but never opened.
    let outside = tempfile::tempdir().unwrap();
    fs::write(
        outside.path().join("outside.test.mjs"),
        "// Generated from prompts/leak.prompt.md.\n",
    )
    .unwrap();
    let guarded = Repo::new(&[
        (".gitignore", "test/ignored.test.mjs\n"),
        ("pdd-bindings.json", &json!({"schema_version": "pdd.bindings.v1", "modules": [
            {"module": "../outside.test.mjs", "stories": ["user_stories/s.md"], "prompt": "prompts/bound.prompt.md"},
            {"module": "test/ignored.test.mjs", "stories": ["user_stories/s.md"], "prompt": "prompts/bound.prompt.md"},
            {"module": "test/link.test.mjs", "stories": ["user_stories/s.md"], "prompt": "prompts/bound.prompt.md"}
        ]}).to_string()),
        ("prompts/bound.prompt.md", "# Bound\n\nOwn `test/prose-absent.test.mjs`.\n"),
        ("prompts/leak.prompt.md", "# Leak\n\nVerify nothing.\n"),
        ("test/ignored.test.mjs", "// Generated from prompts/leak.prompt.md.\n"),
    ]);
    symlink(
        outside.path().join("outside.test.mjs"),
        guarded.path("test/link.test.mjs"),
    )
    .unwrap();
    let (code, _, err) =
        guarded.pdd(&["owner", "prompts/bound.prompt.md", "prompts/leak.prompt.md"]);
    assert_eq!(code, 0);
    assert_eq!(err, "Warning: misplaced prompt owner: prompts/bound.prompt.md claims test/ignored.test.mjs, test/link.test.mjs, test/prose-absent.test.mjs. Prompts own production modules, not test files.\n");
}

// ---------------------------------------------------------------- owner helpers (public API)

#[test]
fn header_prompts_read_every_strict_form_in_the_first_4kib_only() {
    let late = format!(
        "#!/usr/bin/env node\n{}// Generated from prompts/cli/late.prompt.md (sha256: {HEX}).\n",
        "// line\n".repeat(10)
    );
    assert_eq!(header_prompts(&late), ["prompts/cli/late.prompt.md"]);
    let forms = [
        "# Generated from prompts/a.prompt.md.".to_string(),
        "\"\"\"Generated from prompts/b.prompt.md.\"\"\"".into(),
        "<!-- Generated from prompts/c.prompt.md -->".into(),
        " * Generated from prompts/d.prompt.md".into(),
        "// Prompt: prompts/e.prompt.md".into(),
        format!("# Prompt: prompts/f.prompt.md sha256={HEX}"),
        "{/* Prompt: prompts/g.prompt.md */}".into(),
        format!("{{/* Generated from prompts/h.prompt.md (sha256: {HEX}) */}}"),
        "// Generated from prompts/a.prompt.md.".into(),
    ]
    .join("\n");
    let want: Vec<String> = "abcdefgh"
        .chars()
        .map(|c| format!("prompts/{c}.prompt.md"))
        .collect();
    assert_eq!(header_prompts(&forms), want);
    assert_eq!(
        header_prompts("---\ntitle: Docs\nprompt: prompts/page.prompt.md\n---\n# Hello\n"),
        ["prompts/page.prompt.md"]
    );
    let cut = "// Generated from prompts/cut.prompt.md";
    for (text, why) in [
        (format!("{}\n// Generated from prompts/far.prompt.md.\n", " ".repeat(4100)), "after 4 KiB"),
        (format!("{}\n{cut} (sha256: {HEX}).\n", " ".repeat(4096 - cut.len() - 1)), "cut by the window"),
        (
            [
                "Generated from the canonical m1_policy prompt.",
                "Prompt: prompts/not-a-comment.prompt.md",
                "const x = \"Generated from prompts/s.prompt.md.\";",
                "// see Generated from prompts/t.prompt.md for details",
                "// Generated from ../outside.prompt.md.",
                "// Generated from /abs/x.prompt.md.",
                "// Generated from prompts/.git/x.prompt.md.",
                &format!("// Generated from prompts/{}.prompt.md.", "y".repeat(1100)),
                "// Generated from prompts/x.md.",
            ]
            .join("\n"),
            "not a header",
        ),
        (
            "# Guide\n\n````md\n```js\n// Prompt: prompts/fake.prompt.md\n```\n// Prompt: prompts/inside.prompt.md\n````\n".to_string(),
            "nested fence",
        ),
    ] {
        assert!(header_prompts(&text).is_empty(), "{why}");
    }
    let entries: Vec<(String, Option<String>)> = header_entries(&format!(
        "// Generated from prompts/a.prompt.md (sha256: {HEX}).\n// Prompt: prompts/b.prompt.md\n# Prompt: prompts/c.prompt.md sha256={HEX}\n// Generated from prompts/a.prompt.md.\n"
    ))
    .iter()
    .map(|e| (e.prompt().to_string(), e.sha256().map(String::from)))
    .collect();
    assert_eq!(
        entries,
        vec![
            ("prompts/a.prompt.md".into(), Some(HEX.into())),
            ("prompts/b.prompt.md".into(), None),
            ("prompts/c.prompt.md".into(), Some(HEX.into())),
        ]
    );
}

#[test]
fn prompt_claims_read_only_the_first_sentence_of_the_opening_paragraph() {
    for (path, text, want) in [
        (
            "prompts/cli/queue.prompt.md",
            "# Queue\n\nOwn `src/queue.mjs` and the entry\n`scripts/run.sh`, and the adapter src/adapter.mjs. It reads `pdd.json`.\n\n## Rules\n\nOwn `src/later.mjs`.\n",
            vec!["scripts/run.sh", "src/adapter.mjs", "src/queue.mjs"],
        ),
        (
            "prompts/cli/x.prompt.md",
            "# X\n\n`src/x.mjs` exports `run(input, ports)` for the [Y rules](y.prompt.md), see [doc](../../docs/x.md#top). More.\n",
            vec!["docs/x.md", "src/x.mjs"],
        ),
        ("prompts/a.prompt.md", "# A\n\n## Purpose\n\nOwn `src/a.mjs`.\n", vec![]),
        (
            "prompts/a.prompt.md",
            "# A\n\nOwn `src/a.mjs` with `x. y` notes and `src/c.mjs`. Own `src/b.mjs`.\n",
            vec!["src/a.mjs", "src/c.mjs"],
        ),
    ] {
        assert_eq!(prompt_claims(path, text), want, "{text}");
    }
}

#[test]
fn header_hash_ignores_approval_metadata_and_json_spacing_but_counts_prose_and_interface() {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../test/fixtures/harbor/prompts/place_order.prompt.md");
    let approved = fs::read_to_string(fixture).unwrap();
    let draft = regex::Regex::new(r#"("prose_sha256": )"[a-f0-9]{64}""#)
        .unwrap()
        .replace(
            &approved.replace("\"status\": \"approved\"", "\"status\": \"draft\""),
            "$1\"\"",
        )
        .into_owned();
    assert_ne!(draft, approved);
    let hash = prompt_header_hash(&draft);
    assert_eq!(
        prompt_header_hash(&approved),
        hash,
        "approval metadata does not count"
    );
    let block = regex::Regex::new(r"(?s)```json\n(.*?)\n```")
        .unwrap()
        .captures(&approved)
        .unwrap()[1]
        .to_string();
    let compact = serde_json::to_string(&serde_json::from_str::<Value>(&block).unwrap()).unwrap();
    assert_eq!(
        prompt_header_hash(&approved.replace(&block, &compact)),
        hash,
        "JSON spacing does not count"
    );
    for (from, to) in [
        ("in whole cents.", "in cents."),
        ("\"maximum\": 20", "\"maximum\": 30"),
        (
            "\"status\": \"approved\",",
            "\"status\": \"approved\", \"kind\": \"partial\",",
        ),
    ] {
        assert_ne!(
            prompt_header_hash(&approved.replace(from, to)),
            hash,
            "{from}"
        );
    }
    let plain = "# No interface\n\nOwn `src/x.mjs`.\n";
    let sha = |t: &str| sha256_hex(t.as_bytes());
    assert_eq!(prompt_header_hash(plain), sha(plain));

    let state = |h: Option<&str>, p: Option<&str>| {
        let s = header_hash_state(h, p.map(str::as_bytes));
        (
            s.expected().map(String::from),
            s.state().to_string(),
            s.legacy(),
        )
    };
    let some = |s: &str| Some(s.to_string());
    assert_eq!(
        state(Some(&hash), Some(&approved)),
        (some(&hash), "current".into(), false)
    );
    assert_eq!(
        state(Some(&sha(&approved)), Some(&approved)),
        (some(&hash), "current".into(), true)
    );
    assert_eq!(
        state(Some(&sha(&draft)), Some(&approved)),
        (some(&hash), "stale".into(), false)
    );
    assert_eq!(
        state(None, Some(&approved)),
        (some(&hash), "none".into(), false)
    );
    assert_eq!(state(Some(&hash), None), (None, "unknown".into(), false));
}

#[test]
fn module_hash_ignores_the_header_and_update_header_hash_refreshes_it_in_place() {
    let base = prompt_header_hash("# Widget\n\nOwn `src/a.mjs`.\n");
    let bare = "// Generated from prompts/widget.prompt.md.\nexport const x = 1;\n";
    for same in [
        format!("// Generated from prompts/widget.prompt.md (sha256: {HEX}).\nexport const x = 1;\n"),
        format!("\u{FEFF}// Generated from prompts/widget.prompt.md (sha256: {base}).\r\nexport const x = 1;\r\n"),
    ] {
        assert_eq!(module_content_hash(bare), module_content_hash(&same));
    }
    assert_ne!(
        module_content_hash(bare),
        module_content_hash(&bare.replace('1', "2"))
    );

    let (updated, changed) = update_header_hash(bare, "prompts/widget.prompt.md", &base);
    assert!(changed);
    assert_eq!(
        updated,
        format!(
            "// Generated from prompts/widget.prompt.md (sha256: {base}).\nexport const x = 1;\n"
        )
    );
    assert!(!update_header_hash(&updated, "prompts/widget.prompt.md", &base).1);
    let eq_style = format!("# Prompt: prompts/widget.prompt.md sha256={HEX}\nx = 1\n");
    assert_eq!(
        update_header_hash(&eq_style, "prompts/widget.prompt.md", &base).0,
        format!("# Prompt: prompts/widget.prompt.md sha256={base}\nx = 1\n")
    );
    let headerless = "export const y = 2;\n";
    assert_eq!(
        update_header_hash(headerless, "prompts/widget.prompt.md", &base),
        (headerless.to_string(), false)
    );
    let spaces = format!(
        "{}!\n// Generated from prompts/widget.prompt.md{}!\n",
        " ".repeat(1050),
        " ".repeat(1000)
    );
    assert!(header_entries(&spaces).is_empty());
    assert!(!update_header_hash(&spaces, "prompts/widget.prompt.md", &base).1);
}

#[test]
fn reminder_text_matches_the_module_status() {
    // reminder_for_module is the single source of the reminder words; check it through a real map.
    let repo = Repo::new(&[
        ("prompts/a.prompt.md", "# A\n\nOwn `src/a.mjs`.\n"),
        (
            "src/a.mjs",
            "// Prompt: prompts/a.prompt.md\nexport const a = 1;\n",
        ),
    ]);
    repo.write(
        "src/a.mjs",
        "// Prompt: prompts/a.prompt.md\nexport const a = 2;\n",
    );
    let result = pdd_core::ownership::changed_map::analyze_changed_map(
        pdd_core::ownership::changed_map::ChangedMapRequest {
            cwd: &repo.root(),
            files: &[],
            from: None,
            all: false,
            branch: false,
        },
    );
    let row = &result.report().unwrap().modules()[0];
    assert_eq!(
        reminder_for_module(row).as_deref(),
        Some("Verify prompts/a.prompt.md still matches src/a.mjs (OK for pure bugfixes or split prompt/code PRs).")
    );
}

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

#[test]
fn scen_crlf_stories_read_the_same_as_lf_in_status_lint_and_affected_tests() {
    let dir = scen_repo(&[
        (
            "prompts/g.prompt.md",
            "# G\n\nOwn `bin/g.py`.\n\n## Dependencies\n\nNone.\n".to_string(),
        ),
        (
            "tests/g.json",
            scen_greet_test(
                json!({"1": ["result", "/stdout", "=", "hello\n"], "2": ["result", "/exit_code", "=", 0]}),
            ),
        ),
        ("user_stories/g.md", SCEN_FLOW_STORY.to_string()),
    ]);
    let d = dir.path();
    let lf_status = scen_json(d, &["status", "--json"]);
    assert_eq!(lf_status["counts"]["stories"], 1);
    let lf_files = scen_json(d, &["status", "--files", "--json"]);
    assert_eq!(lf_files["stories"].as_array().map(Vec::len), Some(1));

    fs::write(
        d.join("repo/user_stories/g.md"),
        SCEN_FLOW_STORY.replace('\n', "\r\n"),
    )
    .unwrap();
    let crlf_status = scen_json(d, &["status", "--json"]);
    assert_eq!(
        crlf_status["counts"]["stories"],
        lf_status["counts"]["stories"]
    );
    assert_eq!(crlf_status["counts"]["tests"], lf_status["counts"]["tests"]);
    assert_eq!(crlf_status["counts"]["orphans"], 0);
    let crlf_files = scen_json(d, &["status", "--files", "--json"]);
    assert_eq!(crlf_files["stories"], lf_files["stories"]);
    let lint = scen_json(d, &["lint", "--json"]);
    assert_eq!(lint["ok"], true, "{lint}");
    assert_eq!(lint["problems"], json!([]));

    // `pdd test --affected --files --json` selects a Story whose only edit is CRLF.
    let simple = "# Simple\n\n## Acceptance criteria\n\n1. Prints hello on stdout.\n";
    fs::write(d.join("repo/user_stories/g.md"), simple).unwrap();
    fs::write(
        d.join("repo/tests/g.json"),
        scen_greet_test(json!({"1": ["result", "/stdout", "=", "hello\n"]})),
    )
    .unwrap();
    scen_git(&d.join("repo"), &["add", "-A"]);
    scen_git(&d.join("repo"), &["commit", "-qm", "simple"]);
    fs::write(
        d.join("repo/user_stories/g.md"),
        simple.replace('\n', "\r\n"),
    )
    .unwrap();
    let affected = scen_json(d, &["test", "--affected", "--files", "--json"]);
    assert_eq!(affected["affected_stories"], json!(["user_stories/g.md"]));
}

#[test]
fn scen_lint_reports_patch_null_warnings_in_text_and_json_and_none_for_set() {
    let story = "# Employee self-service grant read\n\nAs an employee, I want to read my own grant without delegation fields set.\n\n## Acceptance criteria\n\n1. Reading an employee grant returns the grant record when delegation fields are null.\n";
    let actor =
        json!({"actor": {"user_id": "emp-1", "delegation_id": "del-1", "delegator_id": "mgr-1"}});
    let check = json!({"1": [["result", "/ok", "=", true]]});
    let p21 = json!({
        "schema_version": "pdd.scenario.short.v1", "entry_path": "prompts/grant.prompt.md",
        "seeds": {"base_world": {"session": {"token": "abc"}}, "base_input": actor},
        "initial_world": {"$use": "base_world", "patch": {"session": {"token": null}}},
        "steps": [{"id": "finance-reads-grant", "op": "read_grant", "from": "base_input",
                   "patch": {"actor": {"delegation_id": null, "delegator_id": null}}, "checks": check}]
    });
    let p22 = json!({
        "schema_version": "pdd.scenario.short.v1", "entry_path": "prompts/grant.prompt.md",
        "seeds": {"base_input": actor},
        "steps": [{"id": "employee-reads-grant", "op": "read_grant", "from": "base_input",
                   "set": {"/actor/delegation_id": null, "/actor/delegator_id": null}, "checks": check}]
    });
    let dir = scen_repo(&[
        (
            "prompts/grant.prompt.md",
            "# Employee grant service\n\nExpose `read_grant({ actor })` returning `{ ok: boolean }`.\n\n## Domain decisions\n\nAccept an `actor` object with `user_id` and nullable `delegation_id` and `delegator_id` fields.\n".to_string(),
        ),
        ("user_stories/P21-employee-self-service.md", story.to_string()),
        ("tests/P21-employee-self-service.json", serde_json::to_string_pretty(&p21).unwrap()),
        ("user_stories/P22-clean-set.md", story.to_string()),
        ("tests/P22-clean-set.json", serde_json::to_string_pretty(&p22).unwrap()),
    ]);
    let d = dir.path();
    let (code, out, err) = scen_pdd(d, &["lint"]);
    assert_eq!(code, 0, "{out}\n{err}");
    let text = format!("{out}{err}");
    assert!(text.contains("[patch-null-deletes-key]"), "{text}");
    for field in [
        "step \"finance-reads-grant\": \"patch\" sets \"actor.delegation_id\" to null",
        "initial_world: \"patch\" sets \"session.token\" to null",
    ] {
        assert!(text.contains(field), "{field}\n{text}");
    }
    assert!(
        text.contains("Use \"set\": { \"/actor/delegation_id\": null }"),
        "{text}"
    );
    assert!(!text.contains("P22-clean-set"), "{text}");

    let rfc = |v: &Value| {
        v["warnings"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|w| w.as_str().unwrap_or("").contains("RFC 7396"))
            .count()
    };
    assert_eq!(rfc(&scen_json(d, &["lint", "--json"])), 3);
    assert_eq!(rfc(&scen_json(d, &["lint", "--json", "P22-clean-set"])), 0);
}

#[test]
fn scen_polyglot_repo_with_json_test_vectors_reports_no_orphans() {
    let mut files: Vec<(String, String)> = vec![
        (
            "go.mod".into(),
            "module example.com/toml\n\ngo 1.22\n".into(),
        ),
        ("decode.go".into(), "package toml\n".into()),
        (
            "internal/toml-test/tests/invalid/bad.json".into(),
            "[\"not\", \"a\", \"scenario\"]\n".into(),
        ),
    ];
    for i in 0..15 {
        files.push((
            format!("internal/toml-test/tests/valid/array/case-{i}.json"),
            json!({"a": [{"type": "bool", "value": if i % 2 == 0 { "true" } else { "false" }}]})
                .to_string(),
        ));
    }
    let refs: Vec<(&str, String)> = files.iter().map(|(p, t)| (p.as_str(), t.clone())).collect();
    let dir = scen_repo(&refs);
    let d = dir.path();
    let status = scen_json(d, &["status", "--json"]);
    assert_eq!(status["counts"]["stories"], 0);
    assert_eq!(status["counts"]["orphans"], 0);
    assert_eq!(status["orphans"], json!([]));
    assert_eq!(
        scen_json(d, &["status", "--files", "--json"])["orphans"],
        json!([])
    );
    let lint = scen_json(d, &["lint", "--json"]);
    assert_eq!(lint["ok"], true, "{lint}");
    assert_eq!(lint["problems"], json!([]));
}

#[test]
fn scen_test_selection_offline_names_missing_tests_and_unknown_stories() {
    let harbor = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../test/fixtures/harbor");
    let story = fs::read_to_string(harbor.join("user_stories/place-order.md")).unwrap();
    let test = fs::read_to_string(harbor.join("tests/place-order.json")).unwrap();
    let prompt = fs::read_to_string(harbor.join("prompts/place_order.prompt.md")).unwrap();
    let dir = scen_repo(&[
        ("prompts/place_order.prompt.md", prompt),
        (
            "user_stories/phone/p17.md",
            story.replace("# Place a coffee order", "# P17"),
        ),
        ("user_stories/place-order.md", story),
        ("tests/place-order.json", test),
    ]);
    let d = dir.path();
    let line = "user_stories/phone/p17.md has no test: expected tests/p17.json (or p17.json in any test or tests folder).";
    for word in ["p17", "user_stories/phone/p17.md"] {
        let (code, out, err) = scen_pdd(d, &["test", word]);
        assert_eq!(code, 2, "{word}: {out}\n{err}");
        assert!(err.contains(line), "{word}: {err}");
    }
    let (code, out, err) = scen_pdd(d, &["test", "nope"]);
    assert_eq!(code, 2, "{out}\n{err}");
    // Rust names the unknown word only; the JS CLI also listed every Story (recorded as a gap).
    assert!(err.contains("nope"), "{err}");
    let (code, out, err) = scen_pdd(d, &["test", "--files", "place-order"]);
    assert_eq!(code, 0, "{out}\n{err}");
    assert!(out.contains("tests/place-order.json"), "{out}");
}

#[test]
fn scen_story_lint_and_unbound_criteria_findings_match_for_lf_crlf_and_cr_stories() {
    use pdd_lint::story::{collect_story_unbound_criteria_findings, lint_story};
    let lf = SCEN_FLOW_STORY;
    let lint = |text: &str| {
        serde_json::to_value(lint_story(text, "user_stories/greet.md", false)).unwrap()
    };
    for variant in [lf.replace('\n', "\r\n"), lf.replace('\n', "\r")] {
        assert_eq!(lint(&variant), lint(lf), "{variant:?}");
    }
    let partial = json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "story_path": "user_stories/greet.md",
        "criteria": [
            {"id": "AC1", "text": "Prints hello on stdout with trailing newline."},
            {"id": "AC2", "text": "Exits with code 0."}
        ],
        "initial_world": {},
        "steps": [{"step_id": "s1", "entry_path": "prompts/greet.prompt.md", "operation": "cli", "input": {},
                   "checks": [{"criterion_id": "AC1", "target": "result", "path": "/stdout", "op": "equals", "value": "hello\n"}]}]
    })
    .to_string();
    let findings = |story: String| {
        let found = collect_story_unbound_criteria_findings(
            &["user_stories/greet.md".to_string()],
            &[
                "user_stories/greet.md".to_string(),
                "tests/greet.json".to_string(),
            ],
            |p| {
                Some(if p == "user_stories/greet.md" {
                    story.clone()
                } else {
                    partial.clone()
                })
            },
            false,
        );
        format!("{found:?}")
    };
    let lf_findings = findings(lf.to_string());
    assert!(
        lf_findings.contains("story-unbound-criteria"),
        "{lf_findings}"
    );
    assert_eq!(findings(lf.replace('\n', "\r\n")), lf_findings);
}

#[test]
fn scen_test_refuses_duplicate_and_invalid_tests_locally_by_file() {
    let harbor = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../test/fixtures/harbor");
    let story = fs::read_to_string(harbor.join("user_stories/place-order.md")).unwrap();
    let test = fs::read_to_string(harbor.join("tests/place-order.json")).unwrap();
    let with_story = |sp: &str| test.replace("user_stories/place-order.md", sp);
    let dir = scen_repo(&[
        (
            "prompts/place_order.prompt.md",
            fs::read_to_string(harbor.join("prompts/place_order.prompt.md")).unwrap(),
        ),
        (
            "user_stories/phone/p17.md",
            story.replace("# Place a coffee order", "# P17"),
        ),
        ("tests/p17.json", with_story("user_stories/phone/p17.md")),
        (
            "test/runtime/p17.json",
            with_story("user_stories/phone/p17.md"),
        ),
        (
            "user_stories/other.md",
            story.replace("# Place a coffee order", "# Other"),
        ),
        (
            "tests/other.json",
            "{\"schema_version\": \"prompt-runtime.program-scenario.v1\",".to_string(),
        ),
    ]);
    // Rust refuses before any upload with exit 4 and names the file on stderr. (The JS CLI also
    // printed a --json row per refused test and still ran the other Stories; recorded as a gap.)
    let dup = "user_stories/phone/p17.md has 2 files named p17.json: test/runtime/p17.json and tests/p17.json. Keep one.";
    for (word, words) in [
        ("p17", vec!["test/runtime/p17.json", dup]),
        ("tests/p17.json", vec![dup]),
        ("other", vec!["tests/other.json", "invalid JSON"]),
    ] {
        let (code, out, err) = scen_pdd(dir.path(), &["test", word, "--json"]);
        assert_eq!(code, 4, "{word}: {out}\n{err}");
        for text in words {
            assert!(err.contains(text), "{word}: {text}\n{err}");
        }
    }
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

// prove.test.mjs #3633 + #3760, formal-verify Test C: what `pdd prove` prints for people.
#[test]
fn prove_cli_human_output_shows_tiers_formal_and_shadow_bin_guidance() {
    let (_t, root) = prove_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","paths":[{"id":"cli-smoke","tier":"real-host","when":["src/**"],"run":"true"}]}}"#,
        ),
        ("src/app.sh", "echo hi\n"),
    ]);
    prove_git(&root, &["checkout", "-q", "-b", "feat"]);
    prove_put(&root, "src/app.sh", "echo hello\n");
    prove_git(&root, &["commit", "-q", "-am", "greet"]);
    let (code, out, err) = prove_pdd(&root, &["prove"], &[]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.lines().any(|l| l == "Proved."), "{out}");
    assert!(
        !out.contains("Proof tiers:") && !out.contains("Formal: not-applicable"),
        "{out}"
    );
    let (code, out, err) = prove_pdd(&root, &["prove", "--verbose"], &[]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(
        out.contains(
            "Proof tiers: simulated=Proved, real-host run=Proved, adversarial run=Not proved"
        ),
        "{out}"
    );
    assert!(out.contains("Formal: not-applicable"), "{out}");

    // A failing adversarial recipe fails the run and says so in the tier line.
    let (_t, adv) = prove_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","paths":[{"id":"break-it","scope":"adversarial","when":["src/**"],"run":"exit 1"}]}}"#,
        ),
        ("src/app.sh", "echo 1\n"),
    ]);
    prove_git(&adv, &["checkout", "-q", "-b", "feat"]);
    prove_put(&adv, "src/app.sh", "echo 2\n");
    let (code, out, err) = prove_pdd(&adv, &["prove", "--verbose"], &[]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(
        format!("{out}{err}").contains(
            "Proof tiers: simulated=Proved, real-host run=Not proved, adversarial run=Failed"
        ),
        "{out}{err}"
    );

    // An untracked, unignored .venv/bin/pytest blocks the run before any test executes.
    let (_t, py) = prove_repo(&[
        ("pyproject.toml", "[project]\nname = \"demo\"\n"),
        ("tests/test_ok.py", "def test_ok():\n    assert 1 == 1\n"),
    ]);
    prove_put(
        &py,
        ".venv/bin/pytest",
        &format!("#!/bin/sh\necho RAN > {}/ran.txt\nexit 0\n", py.display()),
    );
    fs::set_permissions(
        py.join(".venv/bin/pytest"),
        fs::Permissions::from_mode(0o755),
    )
    .unwrap();
    let (code, out, _) = prove_pdd(&py, &["prove", "--json"], &[]);
    assert_eq!(code, 1, "{out}");
    let receipt: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(
        (&receipt["outcome"], &receipt["test"]),
        (&json!("Failed"), &Value::Null)
    );
    let (code, _, err) = prove_pdd(&py, &["prove"], &[]);
    assert_eq!(code, 1);
    assert!(
        err.contains("[diff-shadow-bin]") && err.contains("under .venv/bin/"),
        "{err}"
    );
    assert!(
        err.contains("Add \".venv/\" to .gitignore") && !err.contains("node_modules/.bin"),
        "{err}"
    );
    assert!(!py.join("ran.txt").exists());
}

// prove.test.mjs live-repo polish #7: a failing `git status` never certifies a clean checkout.
#[test]
fn prove_cli_failed_git_status_reports_unknown_scope() {
    let (_t, root) = prove_repo(&[("pdd.json", r#"{"verify":{"test":"true"}}"#)]);
    let real_git = String::from_utf8(
        Command::new("sh")
            .args(["-c", "command -v git"])
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap()
    .trim()
    .to_string();
    let fake = tempfile::tempdir().unwrap();
    prove_put(
        fake.path(),
        "git",
        &format!("#!/bin/sh\nif [ \"$1\" = status ]; then echo 'fatal: index corrupt' >&2; exit 128; fi\nexec {real_git} \"$@\"\n"),
    );
    fs::set_permissions(fake.path().join("git"), fs::Permissions::from_mode(0o755)).unwrap();
    let path = format!(
        "{}:{}",
        fake.path().display(),
        std::env::var("PATH").unwrap_or_default()
    );
    // Rust reports the unknown scope; unlike JS it still exits 0 and says dirty=false (Rust gap).
    let (_code, out, err) = prove_pdd(
        &root,
        &["prove", "--base", "main", "--json"],
        &[("PATH", &path)],
    );
    let receipt: Value = serde_json::from_str(&out).unwrap_or_else(|_| panic!("{out}{err}"));
    assert_eq!(receipt["proofScope"], json!("unknown"), "{out}");
}

// redteam-hardening "Dogfood fixes": a repo with no origin remote gets an actionable error.
#[test]
fn prove_cli_product_status_without_origin_remote_says_how_to_fix() {
    let (_t, root) = prove_repo(&[
        (
            "product/map.md",
            "# Demo Product: map\nSentence: \"A demo product.\"\nSize: medium (1 CORE Story, 1 part)\n\n## Parts\n| Part | Folder | What it is |\n|---|---|---|\n| api | user_stories/api | Backend API. |\n\n## Stories\n| Id | Tag | Part | Slice | Story |\n|---|---|---|---|---|\n| S01 | CORE | api | 1 | First story |\n",
        ),
        (
            "product/plan.md",
            "# Demo Product: plan\n\n## Runs\n| Run | Part | Slice | Stories | Needs |\n|---|---|---|---|---|\n| r1 | api | 1 | S01 | - |\n",
        ),
    ]);
    for args in [&["product", "status"][..], &["product", "next"][..]] {
        let (code, out, err) = prove_pdd(&root, args, &[]);
        assert_eq!(code, 1, "{args:?}: {out}{err}");
        assert!(err.contains("No Git \"origin\" remote configured"), "{err}");
        assert!(
            err.contains("git remote add origin") && !err.contains("Could not run git"),
            "{err}"
        );
    }
}
