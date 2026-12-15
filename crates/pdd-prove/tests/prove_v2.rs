//! Clean v2 integration test suite for `pdd-prove`:
//! - Tracked-only default diff (`#3948`) & `--include-untracked` opt-in
//! - Zero denylist guessing on `verify/*.sh` / `.github/**` (`#3827`)
//! - Diff-scoped offline lint
//! - `verify.checks[]` & alias `verify.paths[]`, declarative `tier` metadata, `verify.test_paths`, `verify.formal_command`
//! - Clean `--focused` (bare) and `--focused <cmd>` execution
//! - Merge-base trust by default and explicit working-tree opt-in
//! - `--require-clean` & dirty-worktree warnings
//! - Wall-clock timeout, exit `126/127`, and signal (`128+N`) classification
//! - Bug-contrast mode with `--exact-base` / `--no-overlay` (`#3941`) and `--expect-match`

use pdd_prove::{
    run_prove_with_options, ProveOptions, ProveOutput, ProveRequest, EXIT_FAILED, EXIT_NOT_PROVED,
    EXIT_PROVED, EXIT_USAGE, OUTCOME_FAILED, OUTCOME_PROVED,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::TempDir;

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
        "git {args:?} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn write_file(root: &Path, rel: &str, content: &str) {
    let abs = root.join(rel);
    if let Some(parent) = abs.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(abs, content).unwrap();
}

fn make_repo(files: &[(&str, &str)]) -> TempDir {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    for (rel, content) in files {
        write_file(root, rel, content);
    }
    git(root, &["add", "-A"]);
    git(root, &["commit", "-q", "-m", "base"]);
    dir
}

fn host_env() -> BTreeMap<String, String> {
    std::env::vars().collect()
}

fn prove(root: &Path, opts: ProveOptions) -> ProveOutput {
    let env = host_env();
    let req = ProveRequest {
        cwd: root,
        base: Some("main"),
        test: None,
        expect: None,
        overlay: None,
        setup: None,
        timeout_minutes: 2,
        json: true,
        env: &env,
    };
    run_prove_with_options(&req, &opts)
}

fn assert_reason(receipt: &Value, code: &str) {
    assert!(
        receipt["notProvedReasons"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(Value::as_str)
            .any(|reason| reason.contains(code)),
        "missing {code} in {receipt}"
    );
}

#[test]
fn tracked_only_default_ignores_untracked_temp_dirs_and_include_untracked_opts_in() {
    let repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","checks":[{"id":"src-check","when":["src/**"],"run":"true"}]}}"#,
        ),
        ("src/app.sh", "echo v1\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(repo.path(), "src/app.sh", "echo v2\n");
    git(repo.path(), &["add", "src/app.sh"]);
    git(repo.path(), &["commit", "-q", "-m", "update app"]);

    // Untracked temp directory (#3948) must NOT enter touchedFiles or fail prove by default.
    write_file(repo.path(), ".receiver-chain-123/tmp.py", "x = 1\n");
    write_file(repo.path(), "src/untracked_extra.sh", "echo extra\n");

    let out = prove(repo.path(), ProveOptions::default());
    assert_eq!(out.exit_code, EXIT_PROVED);
    let rec = out.receipt.unwrap();
    assert_eq!(rec["schema_version"], json!("pdd.prove.v2"));
    assert_eq!(rec["includeUntracked"], json!(false));
    let touched = rec["touchedFiles"].as_array().unwrap();
    assert!(touched.contains(&json!("src/app.sh")));
    assert!(!touched.contains(&json!(".receiver-chain-123/tmp.py")));
    assert!(!touched.contains(&json!("src/untracked_extra.sh")));

    // Opt-in `--include-untracked` includes untracked files.
    let out_inc = prove(
        repo.path(),
        ProveOptions {
            include_untracked: true,
            ..Default::default()
        },
    );
    assert_eq!(out_inc.exit_code, EXIT_PROVED);
    let rec_inc = out_inc.receipt.unwrap();
    assert_eq!(rec_inc["includeUntracked"], json!(true));
    let touched_inc = rec_inc["touchedFiles"].as_array().unwrap();
    assert!(touched_inc.contains(&json!(".receiver-chain-123/tmp.py")));
    assert!(touched_inc.contains(&json!("src/untracked_extra.sh")));
}

#[test]
fn verify_scripts_and_github_workflows_never_false_fail() {
    let repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","paths":[{"id":"src-unit","when":["src/**"],"run":"true"}]}}"#,
        ),
        ("verify/helper.sh", "#!/bin/sh\nexit 0\n"),
        (".github/workflows/ci.yml", "name: ci\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(
        repo.path(),
        "verify/helper.sh",
        "#!/bin/sh\n# updated\nexit 0\n",
    );
    write_file(repo.path(), ".github/workflows/ci.yml", "name: ci-v2\n");
    git(repo.path(), &["add", "-A"]);
    git(
        repo.path(),
        &["commit", "-q", "-m", "edit ci and verify scripts"],
    );

    let out = prove(repo.path(), ProveOptions::default());
    assert_eq!(out.exit_code, EXIT_PROVED);
    assert_eq!(out.outcome, OUTCOME_PROVED);
    let rec = out.receipt.unwrap();
    assert_eq!(rec["notProvedReasons"].as_array().unwrap().len(), 0);
}

#[test]
fn diff_scoped_lint_ignores_preexisting_errors_in_untouched_prompts() {
    let repo = make_repo(&[
        ("pdd.json", r#"{"verify":{"test":"true"}}"#),
        (
            "prompts/legacy-broken.prompt.md",
            "# Legacy\n\n## Dependencies\n- [missing](./does-not-exist.prompt.md)\n",
        ),
        ("src/app.txt", "v1\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(repo.path(), "src/app.txt", "v2\n");
    git(repo.path(), &["add", "src/app.txt"]);
    git(repo.path(), &["commit", "-q", "-m", "touch unrelated src"]);

    // Untouched broken prompt must not break diff-scoped prove.
    let out = prove(repo.path(), ProveOptions::default());
    assert_eq!(out.exit_code, EXIT_PROVED, "{:?}", out.receipt);
    assert_eq!(out.receipt.unwrap()["lint"]["ok"], json!(true));

    // Touching a broken prompt DOES fail diff-scoped lint.
    write_file(
        repo.path(),
        "prompts/new-broken.prompt.md",
        "# New\n\n## Dependencies\n- [missing](./nope.prompt.md)\n",
    );
    git(repo.path(), &["add", "prompts/new-broken.prompt.md"]);
    git(repo.path(), &["commit", "-q", "-m", "add broken prompt"]);

    let out2 = prove(repo.path(), ProveOptions::default());
    assert_eq!(out2.exit_code, EXIT_FAILED);
    assert_eq!(out2.receipt.unwrap()["lint"]["ok"], json!(false));
}

#[test]
fn verify_checks_and_paths_alias_match_files_and_record_declarative_tiers() {
    let repo = make_repo(&[
        (
            "pdd.json",
            r#"{
  "verify": {
    "test": "true",
    "checks": [
      { "id": "api-real", "name": "API real host", "tier": "real-host", "when": ["api/**"], "run": "echo api-ok" }
    ],
    "paths": [
      { "id": "adv-probe", "name": "Adversarial probe", "tier": "adversarial", "when": ["api/**"], "run": "echo adv-ok" },
      { "id": "unused-ui", "name": "UI check", "when": ["ui/**"], "run": "exit 99" }
    ]
  }
}"#,
        ),
        ("api/server.sh", "echo v1\n"),
        ("ui/index.html", "<p>v1</p>\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(repo.path(), "api/server.sh", "echo v2\n");
    git(repo.path(), &["add", "-A"]);
    git(repo.path(), &["commit", "-q", "-m", "edit api"]);

    let out = prove(repo.path(), ProveOptions::default());
    assert_eq!(out.exit_code, EXIT_PROVED);
    let rec = out.receipt.unwrap();
    let checks = rec["checks"].as_array().unwrap();
    assert_eq!(checks.len(), 2);
    assert_eq!(checks[0]["id"], json!("api-real"));
    assert_eq!(checks[0]["tier"], json!("real-host"));
    assert_eq!(checks[0]["status"], json!("proved"));
    assert_eq!(checks[1]["id"], json!("adv-probe"));
    assert_eq!(checks[1]["tier"], json!("adversarial"));
    assert_eq!(checks[1]["status"], json!("proved"));
    assert_eq!(rec["paths"], rec["checks"]);
    assert_eq!(rec["proofTiers"]["simulated"]["status"], json!("Proved"));
    assert_eq!(rec["proofTiers"]["realHost"]["status"], json!("Proved"));
    assert_eq!(rec["proofTiers"]["adversarial"]["status"], json!("Proved"));
}

#[test]
fn verify_test_paths_skips_repo_test_when_no_touched_files_match() {
    let repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"exit 42","test_paths":["crates/**"]}}"#,
        ),
        ("docs/guide.md", "v1\n"),
        ("crates/lib.rs", "fn a() {}\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(repo.path(), "docs/guide.md", "v2\n");
    git(repo.path(), &["add", "-A"]);
    git(repo.path(), &["commit", "-q", "-m", "docs only"]);

    let out = prove(repo.path(), ProveOptions::default());
    assert_eq!(out.exit_code, EXIT_PROVED);
    let rec = out.receipt.unwrap();
    assert!(rec["test"].is_null());
    assert_eq!(rec["summary"], json!("Lint clean · no code files changed"));

    // Editing a file matching `verify.test_paths` runs `verify.test` (which exits 42 -> Failed).
    write_file(repo.path(), "crates/lib.rs", "fn a() { let _ = 1; }\n");
    git(repo.path(), &["add", "-A"]);
    git(repo.path(), &["commit", "-q", "-m", "touch crate"]);

    let out2 = prove(repo.path(), ProveOptions::default());
    assert_eq!(out2.exit_code, EXIT_FAILED);
    assert_eq!(out2.receipt.unwrap()["test"]["exitCode"], json!(42));
}

#[test]
fn focused_runs_matched_checks_or_an_explicit_local_command() {
    let repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"exit 99","checks":[{"id":"src-check","when":["src/**","tests/**"],"run":"sh scripts/run_tests.sh"}]}}"#,
        ),
        (
            "scripts/run_tests.sh",
            "#!/bin/sh\necho wrapper-ran > wrapper.txt\n",
        ),
        ("src/app.py", "x = 1\n"),
        ("tests/test_app.py", "def test_a(): pass\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(repo.path(), "src/app.py", "x = 2\n");
    write_file(
        repo.path(),
        "tests/test_app.py",
        "def test_a(): assert 1 == 1\n",
    );
    git(repo.path(), &["add", "-A"]);
    git(repo.path(), &["commit", "-q", "-m", "update app and test"]);

    let bare = prove(
        repo.path(),
        ProveOptions {
            focused: true,
            ..Default::default()
        },
    );
    assert_eq!(bare.exit_code, EXIT_PROVED, "{:?}", bare.receipt);
    let rec = bare.receipt.unwrap();
    assert!(rec["test"].is_null());
    assert_eq!(rec["checks"].as_array().unwrap().len(), 1);
    assert_eq!(
        rec["checks"][0]["matchedFiles"],
        json!(["src/app.py", "tests/test_app.py"])
    );
    assert_eq!(rec["checks"][0]["run"], json!("sh scripts/run_tests.sh"));
    assert_eq!(rec["checks"][0]["exitCode"], json!(0));
    assert_eq!(
        fs::read_to_string(repo.path().join("wrapper.txt"))
            .unwrap()
            .trim(),
        "wrapper-ran"
    );

    let focused_command = "echo custom-ran > custom.txt";
    let strict = prove(
        repo.path(),
        ProveOptions {
            focused: true,
            focused_command: Some(focused_command.to_string()),
            trust_base: true,
            ..Default::default()
        },
    );
    assert_eq!(strict.exit_code, EXIT_NOT_PROVED);
    let rec = strict.receipt.unwrap();
    assert!(rec["test"].is_null());
    assert_reason(&rec, "[trust-base-focused-command]");
    assert!(!repo.path().join("custom.txt").exists());

    {
        let trust_worktree = true;
        let local = prove(
            repo.path(),
            ProveOptions {
                focused: true,
                focused_command: Some(focused_command.to_string()),
                trust_worktree,
                ..Default::default()
            },
        );
        assert_eq!(local.exit_code, EXIT_PROVED, "{:?}", local.receipt);
        let rec = local.receipt.unwrap();
        assert_eq!(rec["test"]["command"], json!(focused_command));
        assert_eq!(rec["test"]["focused"], json!(true));
        assert_eq!(rec["test"]["exitCode"], json!(0));
        assert_eq!(rec["trustMode"], json!("worktree"));
        assert_eq!(rec["trustWorktree"], json!(trust_worktree));
        assert_eq!(
            fs::read_to_string(repo.path().join("custom.txt"))
                .unwrap()
                .trim(),
            "custom-ran"
        );
        fs::remove_file(repo.path().join("custom.txt")).unwrap();
    }
}

#[test]
fn focused_without_matches_reports_that_no_check_ran() {
    let repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"exit 99","checks":[{"id":"ui-only","when":["ui/**"],"run":"exit 98"}]}}"#,
        ),
        ("src/app.py", "x = 1\n"),
    ]);
    write_file(repo.path(), "src/app.py", "x = 2\n");
    let out = prove(
        repo.path(),
        ProveOptions {
            focused: true,
            ..Default::default()
        },
    );
    assert_eq!(out.exit_code, EXIT_NOT_PROVED);
    let rec = out.receipt.unwrap();
    assert!(rec["test"].is_null());
    assert_eq!(rec["checks"], json!([]));
    assert_reason(&rec, "[focused-no-checks-matched]");
}

#[test]
fn prove_runs_same_offline_lint_gate_including_story_coverage_unchecked_criteria() {
    let repo = make_repo(&[
        ("pdd.json", r#"{"verify":{"test":"true"}}"#),
        ("prompts/calc.prompt.md", "# Calc\n\nAdds two numbers.\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(
        repo.path(),
        "user_stories/calc.md",
        "# Calc\n\nAs a user, I want to add numbers.\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n2. Adding negative numbers returns their sum.\n",
    );
    write_file(
        repo.path(),
        "tests/calc.json",
        r#"{
  "story_path": "user_stories/calc.md",
  "entry_path": "prompts/calc.prompt.md",
  "steps": [
    {
      "id": "s1",
      "op": "add",
      "input": { "a": 2, "b": 3 },
      "checks": {
        "1": [["result", "/sum", "=", 5]]
      }
    }
  ]
}
"#,
    );
    git(repo.path(), &["add", "-A"]);
    git(
        repo.path(),
        &["commit", "-q", "-m", "add story with uncovered criterion"],
    );

    // Run `pdd lint --diff main --json` directly and verify `pdd prove` reports identical errors.
    let mut lint_out = String::new();
    let mut lint_err = String::new();
    let mut lint_req = pdd_lint::runner::LocalLintRequest::new(repo.path(), &[]);
    lint_req.diff = Some(Some("main"));
    lint_req.json = true;
    let lint_rc =
        pdd_lint::runner::run_local_lint_buffered(&lint_req, &mut lint_out, &mut lint_err);
    assert_eq!(lint_rc, 1, "out={lint_out}\nerr={lint_err}");
    let lint_doc: serde_json::Value = serde_json::from_str(&lint_out).unwrap();
    let plain_lint_errors = lint_doc["problems"].as_array().unwrap();
    assert!(plain_lint_errors
        .iter()
        .any(|e| e.as_str().unwrap_or("").contains("[unchecked-criteria]")));

    let out = prove(repo.path(), ProveOptions::default());
    assert_eq!(out.exit_code, EXIT_FAILED, "receipt={:?}", out.receipt);
    let rec = out.receipt.unwrap();
    assert_eq!(rec["lint"]["ok"], json!(false));
    assert_eq!(
        rec["lint"]["errors"].as_array().unwrap(),
        plain_lint_errors,
        "pdd prove must emit the exact same offline lint errors as pdd lint --diff"
    );
}

#[test]
fn strict_base_trust_withholds_protected_scripts_while_local_proofs_run_them() {
    let repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"sh scripts/test.sh","trust_files":["scripts/**","package.json"]}}"#,
        ),
        ("scripts/test.sh", "#!/bin/sh\nexit 0\n"),
        ("src/app.txt", "v1\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(repo.path(), "src/app.txt", "v2\n");
    git(repo.path(), &["commit", "-qam", "edit src"]);

    for (trust_base, mode) in [(false, "base"), (true, "base")] {
        let clean = prove(
            repo.path(),
            ProveOptions {
                trust_base,
                ..Default::default()
            },
        );
        assert_eq!(clean.exit_code, EXIT_PROVED);
        let rec = clean.receipt.unwrap();
        assert_eq!(rec["trustMode"], json!(mode));
        assert_eq!(rec["test"]["exitCode"], json!(0));
    }

    write_file(
        repo.path(),
        "scripts/test.sh",
        "#!/bin/sh\necho changed > ran.txt\n",
    );
    git(repo.path(), &["commit", "-qam", "edit trusted script"]);
    let strict = prove(
        repo.path(),
        ProveOptions {
            trust_base: true,
            ..Default::default()
        },
    );
    assert_eq!(strict.exit_code, EXIT_NOT_PROVED);
    assert!(!repo.path().join("ran.txt").exists());
    let rec = strict.receipt.unwrap();
    assert_eq!(rec["trustMode"], json!("base"));
    assert_eq!(rec["untrustedFiles"], json!(["scripts/test.sh"]));
    assert!(rec["test"].is_null());
    assert_reason(&rec, "[trust-base-files]");

    {
        let trust_worktree = true;
        let local = prove(
            repo.path(),
            ProveOptions {
                trust_worktree,
                ..Default::default()
            },
        );
        assert_eq!(local.exit_code, EXIT_PROVED, "{:?}", local.receipt);
        assert!(repo.path().join("ran.txt").exists());
        let rec = local.receipt.unwrap();
        assert_eq!(rec["trustMode"], json!("worktree"));
        assert_eq!(rec["trustWorktree"], json!(trust_worktree));
        assert_eq!(rec["test"]["exitCode"], json!(0));
        fs::remove_file(repo.path().join("ran.txt")).unwrap();
    }

    let conflict = prove(
        repo.path(),
        ProveOptions {
            trust_base: true,
            trust_worktree: true,
            ..Default::default()
        },
    );
    assert_eq!(conflict.exit_code, EXIT_USAGE);
    assert_eq!(conflict.outcome, OUTCOME_FAILED);
    assert!(conflict.receipt.is_none());
}

#[test]
fn require_clean_aborts_before_running_recipes_and_passes_on_clean_commit() {
    let marker_repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"touch ran_test.txt","checks":[{"id":"src","when":["src/**"],"run":"touch ran_check.txt"}]}}"#,
        ),
        ("src/app.txt", "v1\n"),
    ]);
    git(marker_repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(marker_repo.path(), "src/app.txt", "v2\n");

    let out_dirty = prove(
        marker_repo.path(),
        ProveOptions {
            require_clean: true,
            ..Default::default()
        },
    );
    assert_eq!(out_dirty.exit_code, EXIT_NOT_PROVED);
    let rec = out_dirty.receipt.unwrap();
    assert_eq!(rec["dirty"], json!(true));
    assert_eq!(rec["proofScope"], json!("working-tree"));
    assert!(rec["test"].is_null());
    assert_eq!(rec["checks"], json!([]));
    assert!(
        !marker_repo.path().join("ran_test.txt").exists(),
        "--require-clean must abort before running verify.test"
    );
    assert!(
        !marker_repo.path().join("ran_check.txt").exists(),
        "--require-clean must abort before running verify.checks"
    );

    git(marker_repo.path(), &["add", "-A"]);
    git(marker_repo.path(), &["commit", "-q", "-m", "commit"]);
    let out_clean = prove(
        marker_repo.path(),
        ProveOptions {
            require_clean: true,
            ..Default::default()
        },
    );
    assert_eq!(out_clean.exit_code, EXIT_PROVED);
    let rec_c = out_clean.receipt.unwrap();
    assert_eq!(rec_c["dirty"], json!(false));
    assert_eq!(rec_c["proofScope"], json!("commit"));
    assert!(marker_repo.path().join("ran_test.txt").exists());
    assert!(marker_repo.path().join("ran_check.txt").exists());
}

#[test]
fn missing_runner_signal_interruption_and_wall_clock_timeout_return_not_proved() {
    // 1. Missing runner (exit 127)
    let r1 = make_repo(&[(
        "pdd.json",
        r#"{"verify":{"test":"nonexistent_runner_pdd_v2_999"}}"#,
    )]);
    let o1 = prove(r1.path(), ProveOptions::default());
    assert_eq!(o1.exit_code, EXIT_NOT_PROVED);
    assert_eq!(o1.receipt.unwrap()["test"]["missingRunner"], json!(true));

    // 2. Signal termination (exit 130 / SIGINT)
    let r2 = make_repo(&[("pdd.json", r#"{"verify":{"test":"exit 130"}}"#)]);
    let o2 = prove(r2.path(), ProveOptions::default());
    assert_eq!(o2.exit_code, EXIT_NOT_PROVED);
    let rec2 = o2.receipt.unwrap();
    assert_eq!(rec2["test"]["interrupted"], json!(true));
    assert_eq!(rec2["test"]["signal"], json!("SIGINT (exit 130)"));

    // 3. Explicit wall-clock timeout
    let r3 = make_repo(&[("pdd.json", r#"{"verify":{"test":"sleep 5"}}"#)]);
    let o3 = prove(
        r3.path(),
        ProveOptions {
            timeout_ms_override: Some(150),
            ..Default::default()
        },
    );
    assert_eq!(o3.exit_code, EXIT_NOT_PROVED);
    assert_eq!(o3.receipt.unwrap()["test"]["timedOut"], json!(true));
}

#[test]
fn bug_contrast_exact_base_fixes_3941_false_base_passes() {
    // Scenario (#3941): Base already has a failing test for the bug, AND the branch also refactored
    // the test file so overlaying head's test onto base would make base pass or behave differently.
    // With `--exact-base` / `--no-overlay`, base runs its verbatim test (fails with BUG_3941)
    // and head runs its fixed code+test (passes) -> Proved!
    let repo = make_repo(&[
        ("src/app.sh", "echo buggy\n"),
        (
            "tests/check.sh",
            "#!/bin/sh\nout=$(sh src/app.sh)\nif [ \"$out\" = \"fixed\" ]; then exit 0; fi\necho BUG_3941 >&2\nexit 1\n",
        ),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "fix"]);
    write_file(repo.path(), "src/app.sh", "echo fixed\n");
    // Suppose head rewrote tests/check.sh in a way that passes on base if overlaid!
    write_file(repo.path(), "tests/check.sh", "#!/bin/sh\nexit 0\n");
    git(repo.path(), &["add", "-A"]);
    git(
        repo.path(),
        &["commit", "-q", "-m", "fix bug and rewrite test"],
    );

    let env = host_env();
    let req = ProveRequest {
        cwd: repo.path(),
        base: Some("main"),
        test: Some("sh tests/check.sh"),
        expect: Some("BUG_3941"),
        overlay: None,
        setup: None,
        timeout_minutes: 2,
        json: true,
        env: &env,
    };

    // Default overlay overlays head's rewritten test onto base -> base falsely passes!
    let out_overlay = run_prove_with_options(&req, &ProveOptions::default());
    assert_eq!(out_overlay.exit_code, EXIT_FAILED);
    assert_eq!(out_overlay.receipt.unwrap()["reason"], json!("base-passes"));

    // `--exact-base` runs base verbatim (zero overlays) -> base fails with BUG_3941, head passes -> Proved!
    let out_exact = run_prove_with_options(
        &req,
        &ProveOptions {
            exact_base: true,
            ..Default::default()
        },
    );
    assert_eq!(out_exact.exit_code, EXIT_PROVED);
    let rec = out_exact.receipt.unwrap();
    assert_eq!(rec["schema_version"], json!("pdd.prove.v2"));
    assert_eq!(rec["exactBase"], json!(true));
    assert_eq!(rec["noOverlay"], json!(true));
    assert_eq!(rec["overlayPaths"], json!([]));
    assert_eq!(rec["reason"], json!("proved"));

    // `--no-overlay` also skips test overlays against merge-base.
    let out_no_ov = run_prove_with_options(
        &req,
        &ProveOptions {
            no_overlay: true,
            ..Default::default()
        },
    );
    assert_eq!(out_no_ov.exit_code, EXIT_PROVED);
    let rec_no_ov = out_no_ov.receipt.unwrap();
    assert_eq!(rec_no_ov["exactBase"], json!(false));
    assert_eq!(rec_no_ov["noOverlay"], json!(true));
    assert_eq!(rec_no_ov["overlayPaths"], json!([]));
}

#[test]
fn bug_contrast_exact_base_uses_exact_commit_and_isolates_caller_node_modules() {
    let repo = make_repo(&[
        ("src/app.sh", "echo old\n"),
        (
            "tests/check.sh",
            "#!/bin/sh\nif [ -d node_modules ]; then echo LINKED_CALLER_DEPS; exit 0; fi\necho MISSING_DEPS_OR_BUG >&2\nexit 1\n",
        ),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "fix"]);
    write_file(repo.path(), "src/app.sh", "echo fixed\n");
    write_file(repo.path(), "tests/check.sh", "#!/bin/sh\nexit 0\n");
    git(repo.path(), &["add", "-A"]);
    git(repo.path(), &["commit", "-q", "-m", "fix"]);

    // Advance `main` with a commit AFTER the branch point so exact `main` != merge-base!
    git(repo.path(), &["checkout", "-q", "main"]);
    write_file(repo.path(), "src/main_extra.txt", "advanced\n");
    git(repo.path(), &["add", "-A"]);
    git(repo.path(), &["commit", "-q", "-m", "advance main"]);
    let exact_main_sha = String::from_utf8(
        Command::new("git")
            .args(["rev-parse", "main"])
            .current_dir(repo.path())
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap()
    .trim()
    .to_string();
    git(repo.path(), &["checkout", "-q", "fix"]);

    // Create an untracked caller `node_modules` dir: `--exact-base` must NOT symlink it into base.
    write_file(
        repo.path(),
        "node_modules/pkg/index.js",
        "module.exports = 1;\n",
    );

    let env = host_env();
    let req = ProveRequest {
        cwd: repo.path(),
        base: Some("main"),
        test: Some("sh tests/check.sh"),
        expect: Some("MISSING_DEPS_OR_BUG"),
        overlay: None,
        setup: None,
        timeout_minutes: 2,
        json: true,
        env: &env,
    };
    let out = run_prove_with_options(
        &req,
        &ProveOptions {
            exact_base: true,
            ..Default::default()
        },
    );
    assert_eq!(out.exit_code, EXIT_PROVED, "receipt={:?}", out.receipt);
    let rec = out.receipt.unwrap();
    assert_eq!(rec["baseSha"], json!(exact_main_sha));
    assert_eq!(rec["exactBase"], json!(true));
}

#[test]
fn bug_contrast_expect_match_substring_regex_and_exit_nonzero() {
    let repo = make_repo(&[("src/calc.sh", "echo 'ERR code=503 timeout' >&2; exit 1\n")]);
    git(repo.path(), &["checkout", "-q", "-b", "fix"]);
    write_file(repo.path(), "src/calc.sh", "echo ok; exit 0\n");
    write_file(repo.path(), "tests/repro.sh", "#!/bin/sh\nsh src/calc.sh\n");
    git(repo.path(), &["add", "-A"]);
    git(repo.path(), &["commit", "-q", "-m", "fix calc"]);

    let env = host_env();

    // 1. Substring match
    let req_sub = ProveRequest {
        cwd: repo.path(),
        base: Some("main"),
        test: Some("sh tests/repro.sh"),
        expect: Some("code=503"),
        overlay: None,
        setup: None,
        timeout_minutes: 2,
        json: true,
        env: &env,
    };
    let o_sub = run_prove_with_options(&req_sub, &ProveOptions::default());
    assert_eq!(o_sub.exit_code, EXIT_PROVED);
    assert_eq!(o_sub.receipt.unwrap()["expectMatch"], json!("substring"));

    // 2. Regex match
    let req_re = ProveRequest {
        expect: Some(r"ERR code=\d{3}"),
        ..req_sub.clone()
    };
    let o_re = run_prove_with_options(
        &req_re,
        &ProveOptions {
            expect_match: Some("regex".to_string()),
            ..Default::default()
        },
    );
    assert_eq!(o_re.exit_code, EXIT_PROVED);
    assert_eq!(o_re.receipt.unwrap()["expectMatch"], json!("regex"));

    // 3. exit-nonzero match (allows empty/omitted --expect)
    let req_nz = ProveRequest {
        expect: None,
        ..req_sub.clone()
    };
    let o_nz = run_prove_with_options(
        &req_nz,
        &ProveOptions {
            expect_match: Some("exit-nonzero".to_string()),
            ..Default::default()
        },
    );
    assert_eq!(o_nz.exit_code, EXIT_PROVED);
    assert_eq!(o_nz.receipt.unwrap()["expectMatch"], json!("exit-nonzero"));

    // 4. Wrong symptom -> Not proved (exit 3)
    let req_wrong = ProveRequest {
        expect: Some("SOME_OTHER_ERROR"),
        ..req_sub.clone()
    };
    let o_wrong = run_prove_with_options(&req_wrong, &ProveOptions::default());
    assert_eq!(o_wrong.exit_code, EXIT_NOT_PROVED);
    assert_eq!(o_wrong.receipt.unwrap()["reason"], json!("wrong-reason"));

    // 5. Contradictory `--exact-base` + `--overlay` -> exit 2 (usage error)
    let req_bad = ProveRequest {
        overlay: Some("fixtures/**"),
        ..req_sub
    };
    let o_bad = run_prove_with_options(
        &req_bad,
        &ProveOptions {
            exact_base: true,
            ..Default::default()
        },
    );
    assert_eq!(o_bad.exit_code, EXIT_USAGE);
    assert_eq!(o_bad.outcome, OUTCOME_FAILED);
}

#[test]
fn bug_contrast_require_clean_and_setup_failure() {
    let repo = make_repo(&[("src/app.sh", "echo fail >&2; exit 1\n")]);
    git(repo.path(), &["checkout", "-q", "-b", "fix"]);
    write_file(repo.path(), "src/app.sh", "echo ok\n");

    let env = host_env();
    let req = ProveRequest {
        cwd: repo.path(),
        base: Some("main"),
        test: Some("sh src/app.sh"),
        expect: Some("fail"),
        overlay: None,
        setup: None,
        timeout_minutes: 2,
        json: true,
        env: &env,
    };
    let o_dirty = run_prove_with_options(
        &req,
        &ProveOptions {
            require_clean: true,
            ..Default::default()
        },
    );
    assert_eq!(o_dirty.exit_code, EXIT_NOT_PROVED);
    assert_eq!(o_dirty.receipt.unwrap()["reason"], json!("dirty-worktree"));

    git(repo.path(), &["add", "-A"]);
    git(repo.path(), &["commit", "-q", "-m", "commit fix"]);

    let req_bad_setup = ProveRequest {
        setup: Some("exit 7"),
        ..req
    };
    let o_setup = run_prove_with_options(&req_bad_setup, &ProveOptions::default());
    assert_eq!(o_setup.exit_code, EXIT_NOT_PROVED);
    assert_eq!(o_setup.receipt.unwrap()["reason"], json!("setup-error"));
}

#[test]
fn focused_runs_declared_cargo_commands_without_inferring_test_coverage() {
    let fake_bin = TempDir::new().unwrap();
    let fake_cargo = fake_bin.path().join("cargo");
    fs::write(&fake_cargo, "#!/bin/sh\nexit 0\n").unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&fake_cargo, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let mut env = host_env();
    let orig_path = env.get("PATH").cloned().unwrap_or_default();
    env.insert(
        "PATH".to_string(),
        format!("{}:{orig_path}", fake_bin.path().display()),
    );

    let run_focused = |pdd_json: &str| {
        let repo = make_repo(&[
            ("pdd.json", pdd_json),
            ("crates/demo/tests/integration.rs", "#[test] fn v1() {}\n"),
        ]);
        git(repo.path(), &["checkout", "-q", "-b", "feat"]);
        write_file(
            repo.path(),
            "crates/demo/tests/integration.rs",
            "#[test] fn v2() {}\n",
        );
        git(repo.path(), &["add", "-A"]);
        git(
            repo.path(),
            &["commit", "-q", "-m", "edit integration test"],
        );
        let req = ProveRequest {
            cwd: repo.path(),
            base: Some("main"),
            test: None,
            expect: None,
            overlay: None,
            setup: None,
            timeout_minutes: 2,
            json: true,
            env: &env,
        };
        run_prove_with_options(
            &req,
            &ProveOptions {
                focused: true,
                ..Default::default()
            },
        )
    };

    for (label, cmd) in [
        ("lib-only", "cargo test --locked --workspace --lib"),
        ("doc-only", "cargo test --doc"),
        ("no-run", "cargo test --workspace --no-run"),
        ("clippy", "cargo clippy --workspace --all-targets"),
        ("check", "cargo check --workspace --tests"),
        (
            "other-target",
            "cargo test --locked -p demo --test other_suite",
        ),
        (
            "matching-target",
            "cargo test --locked -p demo --test integration",
        ),
        ("workspace", "cargo test --locked --workspace"),
    ] {
        let cfg = json!({"verify": {"test": "exit 99", "checks": [
            {"id": "chk", "when": ["crates/**"], "run": cmd}
        ]}});
        let out = run_focused(&cfg.to_string());
        assert_eq!(out.exit_code, EXIT_PROVED, "{label}: {:?}", out.receipt);
        let rec = out.receipt.unwrap();
        assert!(rec["test"].is_null(), "{label}: {rec}");
        let checks = rec["checks"].as_array().unwrap();
        assert_eq!(checks.len(), 1, "{label}: {rec}");
        assert_eq!(checks[0]["run"], json!(cmd), "{label}");
        assert_eq!(checks[0]["exitCode"], json!(0), "{label}");
        assert_eq!(
            checks[0]["matchedFiles"],
            json!(["crates/demo/tests/integration.rs"]),
            "{label}"
        );
        assert!(checks[0]["durationMs"].is_number(), "{label}: {rec}");
    }
}

#[test]
fn focused_matches_declared_paths_even_with_unmatched_changes_and_deletions() {
    let repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","checks":[{"id":"a-only","when":["src/a.py"],"run":"sh scripts/test.sh"}]}}"#,
        ),
        ("scripts/test.sh", "#!/bin/sh\nexit 0\n"),
        ("src/a.py", "a = 1\n"),
        ("src/b.py", "b = 1\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(repo.path(), "src/a.py", "a = 2\n");
    write_file(repo.path(), "src/b.py", "b = 2\n");
    git(repo.path(), &["add", "-A"]);
    git(repo.path(), &["commit", "-q", "-m", "edit a and b"]);

    let out_partial = prove(
        repo.path(),
        ProveOptions {
            focused: true,
            ..Default::default()
        },
    );
    assert_eq!(
        out_partial.exit_code, EXIT_NOT_PROVED,
        "{:?}",
        out_partial.receipt
    );
    let rec = out_partial.receipt.unwrap();
    assert!(rec["test"].is_null());
    assert_eq!(rec["touchedFiles"], json!(["src/a.py", "src/b.py"]));
    assert_eq!(rec["checks"][0]["matchedFiles"], json!(["src/a.py"]));
    assert_eq!(rec["checks"][0]["exitCode"], json!(0));
    assert_reason(&rec, "[uncovered-files]");
    assert_reason(&rec, "src/b.py");

    let del_repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","checks":[{"id":"tests-chk","when":["tests/**"],"run":"sh scripts/test.sh"}]}}"#,
        ),
        ("scripts/test.sh", "#!/bin/sh\nexit 0\n"),
        ("tests/test_app.py", "def test_ok(): assert True\n"),
    ]);
    git(del_repo.path(), &["checkout", "-q", "-b", "delete-test"]);
    git(del_repo.path(), &["rm", "-q", "tests/test_app.py"]);
    git(del_repo.path(), &["commit", "-q", "-m", "delete test"]);

    let out_del_focused = prove(
        del_repo.path(),
        ProveOptions {
            focused: true,
            ..Default::default()
        },
    );
    assert_eq!(
        out_del_focused.exit_code, EXIT_PROVED,
        "{:?}",
        out_del_focused.receipt
    );
    let rec = out_del_focused.receipt.unwrap();
    assert!(rec["test"].is_null());
    assert_eq!(
        rec["checks"][0]["matchedFiles"],
        json!(["tests/test_app.py"])
    );
    assert_eq!(rec["checks"][0]["exitCode"], json!(0));

    // Running full `pdd prove` (without `--focused`) executes `verify.test` and proves.
    let out_del_full = prove(del_repo.path(), ProveOptions::default());
    assert_eq!(
        out_del_full.exit_code, EXIT_PROVED,
        "receipt={:?}",
        out_del_full.receipt
    );
    assert_eq!(out_del_full.receipt.unwrap()["test"]["exitCode"], json!(0));
}

#[test]
fn bug_contrast_exact_base_zero_diff_with_caller_node_modules_does_not_falsely_prove() {
    let repo = make_repo(&[(
        "tests/check.sh",
        "#!/bin/sh\nif [ -d node_modules ]; then exit 0; fi\necho MISSING_DEPS >&2\nexit 1\n",
    )]);
    // Zero-diff branch (`HEAD == main`) with untracked caller `node_modules`.
    git(repo.path(), &["checkout", "-q", "-b", "noop-branch"]);
    write_file(
        repo.path(),
        "node_modules/pkg/index.js",
        "module.exports = 1;\n",
    );

    let env = host_env();
    let req = ProveRequest {
        cwd: repo.path(),
        base: Some("main"),
        test: Some("sh tests/check.sh"),
        expect: None,
        overlay: None,
        setup: None,
        timeout_minutes: 2,
        json: true,
        env: &env,
    };
    let out = run_prove_with_options(
        &req,
        &ProveOptions {
            exact_base: true,
            expect_match: Some("exit-nonzero".to_string()),
            ..Default::default()
        },
    );
    assert_ne!(
        out.exit_code, EXIT_PROVED,
        "zero-diff branch under --exact-base must never falsely report Proved: {:?}",
        out.receipt
    );
    assert_eq!(out.exit_code, EXIT_FAILED);
    let rec = out.receipt.unwrap();
    assert_eq!(rec["reason"], json!("head-fails"));
    assert!(rec.get("linkedDependencyDirs").is_none());
}

#[test]
fn invalid_and_unreadable_pdd_json_fail_closed_with_and_without_trust_base() {
    // 1. Invalid JSON `pdd.json` outside `--trust-base` fails closed and NEVER falls back to
    //    `detect_repo_test_command` (package.json test script creates `ran_fallback.txt`).
    let invalid_repo = make_repo(&[
        ("pdd.json", "{ invalid json"),
        (
            "package.json",
            r#"{"name":"demo","scripts":{"test":"touch ran_fallback.txt"}}"#,
        ),
        ("src/app.txt", "v1\n"),
    ]);
    git(invalid_repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(invalid_repo.path(), "src/app.txt", "v2\n");
    git(invalid_repo.path(), &["add", "-A"]);
    git(invalid_repo.path(), &["commit", "-q", "-m", "edit src"]);

    let out_inv_dev = prove(invalid_repo.path(), ProveOptions::default());
    assert_eq!(
        out_inv_dev.exit_code, EXIT_FAILED,
        "receipt={:?}",
        out_inv_dev.receipt
    );
    let rec_inv_dev = out_inv_dev.receipt.unwrap();
    assert!(rec_inv_dev["test"].is_null());
    assert!(!rec_inv_dev["configErrors"].as_array().unwrap().is_empty());
    assert!(
        !invalid_repo.path().join("ran_fallback.txt").exists(),
        "invalid pdd.json must not execute fallback repo tests"
    );

    // A branch can repair invalid base config for local use. Strict trust still refuses execution.
    write_file(
        invalid_repo.path(),
        "pdd.json",
        r#"{"verify":{"test":"touch ran_fallback.txt"}}"#,
    );
    git(invalid_repo.path(), &["add", "pdd.json"]);
    git(
        invalid_repo.path(),
        &["commit", "-q", "-m", "fix pdd.json in branch"],
    );

    let strict = prove(
        invalid_repo.path(),
        ProveOptions {
            trust_base: true,
            ..Default::default()
        },
    );
    assert_eq!(strict.exit_code, EXIT_FAILED, "{:?}", strict.receipt);
    let rec = strict.receipt.unwrap();
    assert!(rec["test"].is_null());
    assert!(
        rec["configErrors"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(Value::as_str)
            .any(|error| error.contains("invalid JSON")),
        "{rec}"
    );
    assert_reason(&rec, "[trust-base-verify-config]");
    assert!(!invalid_repo.path().join("ran_fallback.txt").exists());

    {
        let trust_worktree = true;
        let local = prove(
            invalid_repo.path(),
            ProveOptions {
                trust_worktree,
                ..Default::default()
            },
        );
        assert_eq!(local.exit_code, EXIT_PROVED, "{:?}", local.receipt);
        assert_eq!(local.receipt.unwrap()["test"]["exitCode"], json!(0));
        let marker = invalid_repo.path().join("ran_fallback.txt");
        assert!(marker.exists());
        fs::remove_file(marker).unwrap();
    }

    // Non-UTF-8 configuration must fail closed before an auto-detected package script can run.
    let bad_utf8_repo = make_repo(&[
        (
            "package.json",
            r#"{"name":"demo","scripts":{"test":"touch ran_fallback.txt"}}"#,
        ),
        ("src/app.txt", "v1\n"),
    ]);
    fs::write(bad_utf8_repo.path().join("pdd.json"), [0xff_u8, 0xfe, 0x00]).unwrap();
    git(bad_utf8_repo.path(), &["add", "pdd.json"]);
    git(
        bad_utf8_repo.path(),
        &["commit", "-q", "-m", "add unreadable binary pdd.json"],
    );
    git(bad_utf8_repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(bad_utf8_repo.path(), "src/app.txt", "v2\n");
    git(bad_utf8_repo.path(), &["add", "src/app.txt"]);
    git(bad_utf8_repo.path(), &["commit", "-q", "-m", "edit src"]);

    assert_unreadable_config_blocks_runner(bad_utf8_repo.path());

    // 4. Unreadable `pdd.json` (symlink refused by safe reader) fails closed under default,
    //    `--trust-base`, and `--trust-worktree` (never falls back to `detect_repo_test_command`).
    #[cfg(unix)]
    {
        let sym_repo = make_repo(&[
            ("real.json", r#"{"verify":{"test":"true"}}"#),
            (
                "package.json",
                r#"{"name":"demo","scripts":{"test":"touch ran_fallback.txt"}}"#,
            ),
            ("src/app.txt", "v1\n"),
        ]);
        std::os::unix::fs::symlink("real.json", sym_repo.path().join("pdd.json")).unwrap();
        git(sym_repo.path(), &["add", "pdd.json"]);
        git(
            sym_repo.path(),
            &["commit", "-q", "-m", "add symlink pdd.json"],
        );
        git(sym_repo.path(), &["checkout", "-q", "-b", "feat"]);
        write_file(sym_repo.path(), "src/app.txt", "v2\n");
        git(sym_repo.path(), &["add", "src/app.txt"]);
        git(sym_repo.path(), &["commit", "-q", "-m", "edit src"]);

        assert_unreadable_config_blocks_runner(sym_repo.path());
    }
}

fn assert_unreadable_config_blocks_runner(root: &Path) {
    for (opts, reason) in [
        (ProveOptions::default(), "[trust-base-verify-config]"),
        (
            ProveOptions {
                trust_base: true,
                ..Default::default()
            },
            "[trust-base-verify-config]",
        ),
        (
            ProveOptions {
                trust_worktree: true,
                ..Default::default()
            },
            "[verify-config-unreadable]",
        ),
    ] {
        let out = prove(root, opts);
        assert!(
            matches!(out.exit_code, EXIT_FAILED | EXIT_NOT_PROVED),
            "{:?}",
            out.receipt
        );
        let rec = out.receipt.unwrap();
        assert!(rec["test"].is_null());
        assert_reason(&rec, reason);
        assert!(!root.join("ran_fallback.txt").exists());
    }
}

#[test]
fn strict_trust_withholds_changed_and_new_verify_commands_while_local_proofs_run_them() {
    for base_config in [
        Some(r#"{"verify":{"test":"echo base > ran.txt && exit 1"}}"#),
        None,
    ] {
        let mut files = vec![("src/app.py", "x = 1\n")];
        files.extend(base_config.map(|cfg| ("pdd.json", cfg)));
        let repo = make_repo(&files);
        git(repo.path(), &["checkout", "-q", "-b", "feat"]);
        write_file(repo.path(), "src/app.py", "x = 2\n");
        let local_cmd = "echo branch > ran.txt";
        write_file(
            repo.path(),
            "pdd.json",
            &json!({"verify": {"test": local_cmd}}).to_string(),
        );
        git(repo.path(), &["add", "-A"]);
        git(
            repo.path(),
            &["commit", "-q", "-m", "change verify command"],
        );

        let strict = prove(
            repo.path(),
            ProveOptions {
                trust_base: true,
                ..Default::default()
            },
        );
        assert_eq!(strict.exit_code, EXIT_NOT_PROVED, "{:?}", strict.receipt);
        let rec = strict.receipt.unwrap();
        assert_eq!(rec["trustMode"], json!("base"));
        assert!(rec["test"].is_null());
        assert_reason(&rec, "[trust-base-verify-config]");
        assert!(!repo.path().join("ran.txt").exists());

        {
            let trust_worktree = true;
            let local = prove(
                repo.path(),
                ProveOptions {
                    trust_worktree,
                    ..Default::default()
                },
            );
            assert_eq!(local.exit_code, EXIT_PROVED, "{:?}", local.receipt);
            let rec = local.receipt.unwrap();
            assert_eq!(rec["trustMode"], json!("worktree"));
            assert_eq!(rec["trustWorktree"], json!(trust_worktree));
            assert_eq!(rec["test"]["command"], json!(local_cmd));
            assert_eq!(rec["test"]["exitCode"], json!(0));
            assert_eq!(
                fs::read_to_string(repo.path().join("ran.txt"))
                    .unwrap()
                    .trim(),
                "branch"
            );
            fs::remove_file(repo.path().join("ran.txt")).unwrap();
        }
    }
}

#[test]
fn paths_select_repo_tests_and_matched_checks_without_inferred_coverage() {
    let repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"echo ok","test_paths":["src/api/**"]}}"#,
        ),
        ("src/api/handler.py", "def handle(): return 1\n"),
        ("src/billing/calc.py", "def total(x): return x\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(
        repo.path(),
        "src/billing/calc.py",
        "def total(x): return x * 2\n",
    );
    git(repo.path(), &["add", "-A"]);
    git(repo.path(), &["commit", "-q", "-m", "edit billing"]);

    let out = prove(repo.path(), ProveOptions::default());
    assert_eq!(out.exit_code, EXIT_NOT_PROVED, "{:?}", out.receipt);
    assert_reason(out.receipt.as_ref().unwrap(), "[no-proof-commands]");
    let rec = out.receipt.unwrap();
    assert!(rec["test"].is_null());
    assert_eq!(
        rec["testSkippedReason"],
        json!("no touched files matched verify.test_paths")
    );
    assert_eq!(rec["checks"], json!([]));
    assert_eq!(rec["touchedFiles"], json!(["src/billing/calc.py"]));

    let repo_with_check = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"echo ok","test_paths":["src/api/**"],"checks":[{"id":"billing","when":["src/billing/**"],"run":"echo billing-ok"}]}}"#,
        ),
        ("src/billing/calc.py", "def total(x): return x\n"),
        ("src/payments/charge.py", "def charge(x): return x\n"),
    ]);
    git(repo_with_check.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(
        repo_with_check.path(),
        "src/billing/calc.py",
        "def total(x): return x * 2\n",
    );
    git(repo_with_check.path(), &["add", "-A"]);
    git(
        repo_with_check.path(),
        &["commit", "-q", "-m", "edit billing only"],
    );

    let out_covered = prove(repo_with_check.path(), ProveOptions::default());
    assert_eq!(
        out_covered.exit_code, EXIT_PROVED,
        "receipt={:?}",
        out_covered.receipt
    );

    write_file(
        repo_with_check.path(),
        "src/payments/charge.py",
        "def charge(x): return x + 1\n",
    );
    git(repo_with_check.path(), &["add", "-A"]);
    git(
        repo_with_check.path(),
        &["commit", "-q", "-m", "edit uncovered payments"],
    );

    let out_partial = prove(repo_with_check.path(), ProveOptions::default());
    assert_eq!(
        out_partial.exit_code, EXIT_NOT_PROVED,
        "{:?}",
        out_partial.receipt
    );
    let rec = out_partial.receipt.unwrap();
    assert!(rec["test"].is_null());
    assert_eq!(
        rec["testSkippedReason"],
        json!("no touched files matched verify.test_paths")
    );
    assert_eq!(
        rec["touchedFiles"],
        json!(["src/billing/calc.py", "src/payments/charge.py"])
    );
    assert_eq!(rec["checks"].as_array().unwrap().len(), 1);
    assert_eq!(
        rec["checks"][0]["matchedFiles"],
        json!(["src/billing/calc.py"])
    );
    assert_eq!(rec["checks"][0]["run"], json!("echo billing-ok"));
    assert_eq!(rec["checks"][0]["exitCode"], json!(0));
    assert_reason(&rec, "[uncovered-files]");
    assert_reason(&rec, "src/payments/charge.py");
}

#[test]
fn verify_formal_command_executes_and_never_silently_skips() {
    // Codex false-green #2: `verify.formal_command` must execute and never be silently skipped.
    // 1. Failing `verify.formal_command` returns EXIT_FAILED (1), NEVER Proved.
    let fail_repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","formal_command":"exit 1"}}"#,
        ),
        ("src/app.py", "x = 1\n"),
    ]);
    git(fail_repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(fail_repo.path(), "src/app.py", "x = 2\n");
    git(fail_repo.path(), &["add", "-A"]);
    git(fail_repo.path(), &["commit", "-q", "-m", "edit app"]);

    let out_fail = prove(fail_repo.path(), ProveOptions::default());
    assert_eq!(
        out_fail.exit_code, EXIT_FAILED,
        "failing verify.formal_command must fail prove: {:?}",
        out_fail.receipt
    );
    let rec_fail = out_fail.receipt.unwrap();
    assert_eq!(rec_fail["formal"]["command"], json!("exit 1"));
    assert_eq!(rec_fail["formal"]["ok"], json!(false));
    assert_eq!(rec_fail["formal"]["exitCode"], json!(1));
    assert!(rec_fail["completedPhases"]
        .as_array()
        .unwrap()
        .contains(&json!({"phase": "formal", "status": "failed"})));

    // Removing the formal command withholds execution under strict trust.
    write_file(
        fail_repo.path(),
        "pdd.json",
        r#"{"verify":{"test":"true"}}"#,
    );
    git(fail_repo.path(), &["add", "pdd.json"]);
    git(
        fail_repo.path(),
        &["commit", "-q", "-m", "remove formal_command"],
    );
    let out_tamper = prove(
        fail_repo.path(),
        ProveOptions {
            trust_base: true,
            ..Default::default()
        },
    );
    assert_eq!(
        out_tamper.exit_code, EXIT_NOT_PROVED,
        "{:?}",
        out_tamper.receipt
    );
    let rec_tamper = out_tamper.receipt.unwrap();
    assert!(rec_tamper["test"].is_null());
    assert!(rec_tamper["formal"].is_null());
    assert_reason(&rec_tamper, "[trust-base-verify-config]");

    // 3. Passing `verify.formal_command` executes and records receipt metadata.
    let pass_repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","formal_command":"sh scripts/formal.sh"}}"#,
        ),
        (
            "scripts/formal.sh",
            "#!/bin/sh\necho formal-ok > formal_ran.txt\nexit 0\n",
        ),
        ("src/app.py", "x = 1\n"),
    ]);
    git(pass_repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(pass_repo.path(), "src/app.py", "x = 2\n");
    git(pass_repo.path(), &["add", "-A"]);
    git(pass_repo.path(), &["commit", "-q", "-m", "edit app"]);

    let out_pass = prove(pass_repo.path(), ProveOptions::default());
    assert_eq!(
        out_pass.exit_code, EXIT_PROVED,
        "receipt={:?}",
        out_pass.receipt
    );
    assert!(pass_repo.path().join("formal_ran.txt").exists());
    let rec_pass = out_pass.receipt.unwrap();
    assert_eq!(rec_pass["formal"]["command"], json!("sh scripts/formal.sh"));
    assert_eq!(rec_pass["formal"]["ok"], json!(true));
    assert!(rec_pass["completedPhases"]
        .as_array()
        .unwrap()
        .contains(&json!({"phase": "formal", "status": "ok"})));

    // 4. Missing runner in `verify.formal_command` fails closed as NotProved (exit 3).
    let missing_repo = make_repo(&[(
        "pdd.json",
        r#"{"verify":{"test":"true","formal_command":"nonexistent_formal_runner_pdd_999"}}"#,
    )]);
    let out_missing = prove(missing_repo.path(), ProveOptions::default());
    assert_eq!(
        out_missing.exit_code, EXIT_NOT_PROVED,
        "receipt={:?}",
        out_missing.receipt
    );
    let rec_missing = out_missing.receipt.unwrap();
    assert_eq!(rec_missing["formal"]["missingRunner"], json!(true));
    assert!(rec_missing["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r
            .as_str()
            .unwrap_or("")
            .contains("[formal-runner-unavailable]")));
}

#[test]
fn prove_resolves_cli_tool_needs_on_path_and_bug_contrast_cleans_linked_dep_dir_symlinks() {
    // 1. `verify.paths[].needs` listing a CLI tool on PATH (e.g. `cargo` / mock tool) resolves cleanly.
    let tool_dir = TempDir::new().unwrap();
    let mock_cargo = tool_dir.path().join("mock-cargo-tool");
    fs::write(&mock_cargo, "#!/bin/sh\nexit 0\n").unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&mock_cargo, fs::Permissions::from_mode(0o755)).unwrap();
    }

    let repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","paths":[{"id":"rust-check","when":["src/**"],"needs":["mock-cargo-tool"],"run":"true"}]}}"#,
        ),
        ("src/lib.rs", "pub fn a() -> i32 { 1 }\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(repo.path(), "src/lib.rs", "pub fn a() -> i32 { 2 }\n");
    git(repo.path(), &["add", "-A"]);
    git(repo.path(), &["commit", "-q", "-m", "edit lib"]);

    let mut env: BTreeMap<String, String> = std::env::vars().collect();
    let prev_path = env.get("PATH").cloned().unwrap_or_default();
    let joined = std::env::join_paths(
        std::iter::once(tool_dir.path().to_path_buf()).chain(std::env::split_paths(&prev_path)),
    )
    .unwrap();
    env.insert("PATH".into(), joined.to_string_lossy().into_owned());

    let req = ProveRequest {
        cwd: repo.path(),
        base: Some("main"),
        test: None,
        expect: None,
        overlay: None,
        setup: None,
        timeout_minutes: 2,
        json: true,
        env: &env,
    };
    let out = run_prove_with_options(&req, &ProveOptions::default());
    assert_eq!(out.exit_code, EXIT_PROVED, "receipt={:?}", out.receipt);

    // 2. Non-exact-base bug contrast links untracked `node_modules` dir symlink and cleans up cleanly.
    let contrast_repo = make_repo(&[
        (
            "test.sh",
            "#!/bin/sh\nif [ ! -d node_modules ]; then echo NO_DEPS >&2; exit 2; fi\ngrep -q FIXED app.txt || { echo BUG_MARKER >&2; exit 1; }\n",
        ),
        ("app.txt", "BROKEN\n"),
    ]);
    git(contrast_repo.path(), &["checkout", "-q", "-b", "fix"]);
    write_file(contrast_repo.path(), "app.txt", "FIXED\n");
    git(contrast_repo.path(), &["add", "-A"]);
    git(contrast_repo.path(), &["commit", "-q", "-m", "fix app"]);
    write_file(
        contrast_repo.path(),
        "node_modules/pkg/index.js",
        "module.exports = 1;\n",
    );

    let contrast_req = ProveRequest {
        cwd: contrast_repo.path(),
        base: Some("main"),
        test: Some("sh test.sh"),
        expect: Some("BUG_MARKER"),
        overlay: None,
        setup: None,
        timeout_minutes: 2,
        json: true,
        env: &env,
    };
    let contrast_out = run_prove_with_options(&contrast_req, &ProveOptions::default());
    assert_eq!(
        contrast_out.exit_code, EXIT_PROVED,
        "contrast receipt={:?}",
        contrast_out.receipt
    );
    let rec = contrast_out.receipt.unwrap();
    assert_eq!(rec["linkedDependencyDirs"], json!(["node_modules"]));
}

#[test]
fn audit_default_blocks_branch_config_and_keeps_hard_failures() {
    let repo = make_repo(&[
        ("app.py", "a = 1"),
        ("pdd.json", r#"{"verify":{"test":"true"}}"#),
    ]);
    write_file(
        repo.path(),
        "pdd.json",
        r#"{"verify":{"test":"touch ran"}}"#,
    );
    let out = prove(repo.path(), ProveOptions::default());
    assert_eq!(out.exit_code, EXIT_NOT_PROVED);
    assert_eq!(out.receipt.unwrap()["trustMode"], "base");
    assert!(!repo.path().join("ran").exists());
    write_file(
        repo.path(),
        "app.py",
        "<<<<<<< HEAD\nconflict\n=======\nother\n>>>>>>> topic\n",
    );
    assert_eq!(
        prove(repo.path(), ProveOptions::default()).exit_code,
        EXIT_FAILED
    );
}

#[test]
fn audit_no_command_for_code_or_deleted_test_cannot_prove() {
    for (path, deleted) in [
        ("app.py", false),
        ("page.mdx", false),
        ("tests/test_app.py", true),
    ] {
        let repo = make_repo(&[
            (path, "before"),
            (
                "pdd.json",
                r#"{"verify":{"test":"true","test_paths":["other/**"]}}"#,
            ),
        ]);
        if deleted {
            fs::remove_file(repo.path().join(path)).unwrap();
        } else {
            write_file(repo.path(), path, "after");
        }
        let out = prove(
            repo.path(),
            ProveOptions {
                focused: deleted,
                ..Default::default()
            },
        );
        assert_eq!(out.exit_code, EXIT_NOT_PROVED, "{path}");
        let rec = out.receipt.unwrap();
        assert!(rec["test"].is_null());
        assert_eq!(rec["checks"], json!([]));
    }
}

#[test]
fn audit_records_are_lint_only_even_in_isolated_mode() {
    let repo = make_repo(&[(".pdd/.gitignore", "old"), (".pdd/records/a.json", "{}")]);
    write_file(repo.path(), ".pdd/.gitignore", "new");
    write_file(repo.path(), ".pdd/records/a.json", "[]");
    let out = prove(
        repo.path(),
        ProveOptions {
            isolated: true,
            ..Default::default()
        },
    );
    assert_eq!(out.exit_code, EXIT_PROVED, "{:?}", out.receipt);
    let rec = out.receipt.unwrap();
    assert_eq!(rec["isolated"], true);
    assert_eq!(rec["lockWaitMs"], 0);
    assert_eq!(rec["summary"], "Lint clean · no code files changed");
}

#[test]
fn audit_untracked_runner_inputs_block_discovery_without_expanding_scope() {
    let repo = make_repo(&[
        ("package.json", r#"{"scripts":{"test":"touch ran"}}"#),
        ("app.js", "before"),
    ]);
    write_file(repo.path(), "app.js", "after");
    for input in [
        ".npmrc",
        ".cargo/config.toml",
        ".mvn/maven.config",
        "jest.config.ts",
        "tox.ini",
        "build.gradle.kts",
    ] {
        write_file(repo.path(), input, "");
        let out = prove(repo.path(), ProveOptions::default());
        assert_eq!(out.exit_code, EXIT_NOT_PROVED, "{input}");
        let rec = out.receipt.unwrap();
        assert_reason(&rec, "[trust-base-test-discovery]");
        assert_eq!(rec["touchedFiles"], json!(["app.js"]));
        assert!(!repo.path().join("ran").exists());
        fs::remove_file(repo.path().join(input)).unwrap();
    }
}

#[cfg(unix)]
#[test]
fn audit_local_python_works_in_all_trust_and_isolation_modes() {
    use std::os::unix::fs::PermissionsExt;
    let repo = make_repo(&[
        ("pytest.ini", "[pytest]"),
        ("app.py", "before"),
        (".gitignore", ".venv/"),
    ]);
    write_file(repo.path(), "app.py", "after");
    write_file(
        repo.path(),
        ".venv/bin/pytest",
        "#!/bin/sh\ngrep after app.py && echo local-python\n",
    );
    fs::set_permissions(
        repo.path().join(".venv/bin/pytest"),
        fs::Permissions::from_mode(0o755),
    )
    .unwrap();
    for isolated in [false, true] {
        for trust_worktree in [false, true] {
            let out = prove(
                repo.path(),
                ProveOptions {
                    isolated,
                    trust_worktree,
                    ..Default::default()
                },
            );
            assert_eq!(out.exit_code, EXIT_PROVED, "{:?}", out.receipt);
            assert_eq!(out.receipt.unwrap()["test"]["command"], ".venv/bin/pytest");
        }
    }
}
