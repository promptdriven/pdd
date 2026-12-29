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

#[path = "../../test-support/executable.rs"]
mod test_executable;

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
    test_executable::write_executable(&fake_cargo, "#!/bin/sh\nexit 0\n", 0o755);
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
    test_executable::write_executable(&mock_cargo, "#!/bin/sh\nexit 0\n", 0o755);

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
    let repo = make_repo(&[
        ("pytest.ini", "[pytest]"),
        ("app.py", "before"),
        (".gitignore", ".venv/"),
    ]);
    write_file(repo.path(), "app.py", "after");
    test_executable::write_executable(
        &repo.path().join(".venv/bin/pytest"),
        "#!/bin/sh\ngrep after app.py && echo local-python\n",
        0o755,
    );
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

#[test]
fn native_only_boundary_enforces_real_host_floor_and_base_trust_guard() {
    let native_prompt = "---\nkind: native-only\nreason: Talks directly to a real host DB.\n---\n\n# DB adapter\n\nReads and writes host storage.\n";
    let repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","checks":[{"id":"unit-db","tier":"simulated","when":["src/**"],"run":"true"}]}}"#,
        ),
        ("prompts/db-adapter.prompt.md", native_prompt),
        (
            "src/db_adapter.py",
            "# Prompt: prompts/db-adapter.prompt.md\ndef connect(): return 1\n",
        ),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(
        repo.path(),
        "src/db_adapter.py",
        "# Prompt: prompts/db-adapter.prompt.md\ndef connect(): return 2\n",
    );
    git(repo.path(), &["add", "src/db_adapter.py"]);
    git(
        repo.path(),
        &["commit", "-q", "-m", "edit native-only adapter"],
    );

    // 1. Only simulated test + simulated check ran -> fails closed with exit 3.
    let out = prove(repo.path(), ProveOptions::default());
    assert_eq!(out.exit_code, EXIT_NOT_PROVED);
    let rec = out.receipt.unwrap();
    assert_eq!(rec["proofTiers"]["simulated"]["status"], json!("Proved"));
    assert_eq!(rec["proofTiers"]["realHost"]["status"], json!("Not proved"));
    assert_eq!(
        rec["nativeOnlyBoundaries"],
        json!([{"path": "src/db_adapter.py", "prompts": ["prompts/db-adapter.prompt.md"], "covered": false}])
    );
    assert_reason(&rec, "[native-only-real-host-required]");
    assert_reason(&rec, "src/db_adapter.py");
    assert_reason(&rec, "prompts/db-adapter.prompt.md");

    // 2. Stripping `kind: native-only` and the `Prompt:` header on the branch still triggers
    //    the merge-base real-host floor under default `--trust-base`.
    write_file(
        repo.path(),
        "prompts/db-adapter.prompt.md",
        "# DB adapter\n\nReads and writes host storage.\n",
    );
    write_file(
        repo.path(),
        "src/db_adapter.py",
        "def connect(): return 3\n",
    );
    let stripped = prove(repo.path(), ProveOptions::default());
    assert_eq!(stripped.exit_code, EXIT_NOT_PROVED);
    assert_reason(
        &stripped.receipt.unwrap(),
        "[native-only-real-host-required]",
    );

    // Restore native-only prompt & header and bind a real-host check on worktree.
    write_file(repo.path(), "prompts/db-adapter.prompt.md", native_prompt);
    write_file(
        repo.path(),
        "src/db_adapter.py",
        "# Prompt: prompts/db-adapter.prompt.md\ndef connect(): return 2\n",
    );
    write_file(
        repo.path(),
        "pdd.json",
        r#"{"verify":{"test":"true","checks":[{"id":"db-real","tier":"real-host","when":["src/db_adapter.py"],"run":"echo real-ok"}]}}"#,
    );
    let proved = prove(
        repo.path(),
        ProveOptions {
            trust_worktree: true,
            ..ProveOptions::default()
        },
    );
    assert_eq!(proved.exit_code, EXIT_PROVED);
    let rec = proved.receipt.unwrap();
    assert_eq!(rec["proofTiers"]["realHost"]["status"], json!("Proved"));
    assert_eq!(
        rec["nativeOnlyBoundaries"],
        json!([{"path": "src/db_adapter.py", "prompts": ["prompts/db-adapter.prompt.md"], "covered": true}])
    );

    // 3. A failing real-host check exits 1 (Failed) without adding a bogus missing-recipe reason.
    write_file(
        repo.path(),
        "pdd.json",
        r#"{"verify":{"test":"true","checks":[{"id":"db-real","tier":"real-host","when":["src/db_adapter.py"],"run":"exit 1"}]}}"#,
    );
    let failed = prove(
        repo.path(),
        ProveOptions {
            trust_worktree: true,
            ..ProveOptions::default()
        },
    );
    assert_eq!(failed.exit_code, EXIT_FAILED);
    let failed_rec = failed.receipt.unwrap();
    assert_eq!(failed_rec["outcome"], json!(OUTCOME_FAILED));
    assert!(
        !failed_rec["notProvedReasons"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(Value::as_str)
            .any(|r| r.contains("[native-only-real-host-required]")),
        "failing real-host check should not emit missing-recipe reason: {failed_rec}"
    );
}

#[test]
fn native_only_frontmatter_owns_and_prompt_only_shortcut() {
    let native_prompt = "---\nkind: native-only\nreason: Manages native assets without source headers.\nowns:\n  - assets/native/**\n---\n\n# Native assets\n\nNative platform configuration.\n";
    let repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","test_paths":["assets/**"]}}"#,
        ),
        ("prompts/native-assets.prompt.md", native_prompt),
        ("assets/native/device.cfg", "mode=1\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "prompt-only"]);
    write_file(
        repo.path(),
        "prompts/native-assets.prompt.md",
        &format!("{native_prompt}\nExtra clarification.\n"),
    );
    git(repo.path(), &["commit", "-qam", "prompt-only edit"]);

    // Prompt-only edit on a `kind: native-only` prompt still takes the prompt-only shortcut.
    let po = prove(repo.path(), ProveOptions::default());
    assert_eq!(po.exit_code, EXIT_PROVED);
    assert_eq!(
        po.receipt.unwrap()["summary"],
        json!("Lint clean · no code files changed")
    );

    // Editing a file claimed only via YAML `owns:` enforces the real-host floor.
    write_file(repo.path(), "assets/native/device.cfg", "mode=2\n");
    let blocked = prove(repo.path(), ProveOptions::default());
    assert_eq!(blocked.exit_code, EXIT_NOT_PROVED);
    let rec = blocked.receipt.unwrap();
    assert_reason(&rec, "[native-only-real-host-required]");
    assert_reason(&rec, "assets/native/device.cfg");
}

#[test]
fn verify_required_tiers_enforces_declared_tier_floors() {
    let repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","required_tiers":["real-host","adversarial"],"checks":[{"id":"real","tier":"real-host","when":["src/**"],"run":"true"}]}}"#,
        ),
        ("src/app.sh", "echo v1\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(repo.path(), "src/app.sh", "echo v2\n");
    git(repo.path(), &["commit", "-qam", "edit app"]);

    let missing_adv = prove(repo.path(), ProveOptions::default());
    assert_eq!(missing_adv.exit_code, EXIT_NOT_PROVED);
    let rec = missing_adv.receipt.unwrap();
    assert_reason(&rec, "[required-tier-not-proved]");
    assert_reason(&rec, "adversarial");

    write_file(
        repo.path(),
        "pdd.json",
        r#"{"verify":{"test":"true","required_tiers":["real-host","adversarial"],"checks":[{"id":"real","tier":"real-host","when":["src/**"],"run":"true"},{"id":"adv","tier":"adversarial","when":["src/**"],"run":"true"}]}}"#,
    );
    let ok = prove(
        repo.path(),
        ProveOptions {
            trust_worktree: true,
            ..ProveOptions::default()
        },
    );
    assert_eq!(ok.exit_code, EXIT_PROVED);
    let ok_rec = ok.receipt.unwrap();
    assert_eq!(ok_rec["outcome"], json!(OUTCOME_PROVED));
    assert_eq!(ok_rec["proofTiers"]["realHost"]["status"], json!("Proved"));
    assert_eq!(
        ok_rec["proofTiers"]["adversarial"]["status"],
        json!("Proved")
    );
}

#[test]
fn native_only_snapshot_isolation_and_deleted_and_binary_files() {
    // 1. Snapshot isolation: prompt is NOT native-only on base (with `owns: [src/legacy.sh]`),
    //    becomes `kind: native-only` on head with `owns: [src/new_native.sh]`.
    //    Editing `src/legacy.sh` must NOT inherit native-only status from head's different `owns:`.
    let base_prompt = "---\nowns:\n  - src/legacy.sh\n---\n\n# Helper\n\nCheckable prompt.\n";
    let head_prompt = "---\nkind: native-only\nreason: Native boundary.\nowns:\n  - src/new_native.sh\n---\n\n# Helper\n\nNative boundary.\n";
    let repo = make_repo(&[
        ("pdd.json", r#"{"verify":{"test":"true"}}"#),
        ("prompts/helper.prompt.md", base_prompt),
        ("src/legacy.sh", "echo v1\n"),
        ("src/new_native.sh", "echo n1\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(repo.path(), "prompts/helper.prompt.md", head_prompt);
    write_file(repo.path(), "src/legacy.sh", "echo v2\n");
    git(repo.path(), &["commit", "-qam", "edit legacy only"]);
    let iso = prove(repo.path(), ProveOptions::default());
    assert_eq!(
        iso.exit_code, EXIT_PROVED,
        "non-native base owns must not leak across snapshots: {:?}",
        iso.receipt
    );

    // 2. Deleted native-only file & non-UTF-8 binary file do not panic and still enforce floor.
    let native_prompt =
        "---\nkind: native-only\nreason: Real host adapter.\n---\n\n# Adapter\n\nHost boundary.\n";
    let repo2 = make_repo(&[
        ("pdd.json", r#"{"verify":{"test":"true"}}"#),
        ("prompts/adapter.prompt.md", native_prompt),
        (
            "src/adapter.sh",
            "# Prompt: prompts/adapter.prompt.md\necho ok\n",
        ),
    ]);
    git(repo2.path(), &["checkout", "-q", "-b", "del-and-bin"]);
    fs::remove_file(repo2.path().join("src/adapter.sh")).unwrap();
    fs::write(
        repo2.path().join("src/blob.bin"),
        [0xff_u8, 0x00, 0xfe, 0x01],
    )
    .unwrap();
    git(repo2.path(), &["add", "-A"]);
    git(
        repo2.path(),
        &["commit", "-qm", "delete adapter and add binary"],
    );
    let del = prove(repo2.path(), ProveOptions::default());
    assert_eq!(del.exit_code, EXIT_NOT_PROVED);
    let rec = del.receipt.unwrap();
    assert_reason(&rec, "[native-only-real-host-required]");
    assert_reason(&rec, "src/adapter.sh");
}

#[test]
fn native_only_base_own_claim_scope_integration_and_owned_binary() {
    // 1. Base prompt owns `src/own_adapter.sh` via opening `Own` prose claim; branch deletes the claim.
    let base_prompt = "---\nkind: native-only\nreason: Host IO adapter.\n---\n\n# Own adapter\n\nOwn `src/own_adapter.sh` for host IO.\n";
    let stripped_prompt = "---\nkind: native-only\nreason: Host IO adapter.\n---\n\n# Own adapter\n\nHost IO documentation.\n";
    let repo = make_repo(&[
        ("pdd.json", r#"{"verify":{"test":"true"}}"#),
        ("prompts/own-adapter.prompt.md", base_prompt),
        ("src/own_adapter.sh", "echo v1\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "strip-own"]);
    write_file(
        repo.path(),
        "prompts/own-adapter.prompt.md",
        stripped_prompt,
    );
    write_file(repo.path(), "src/own_adapter.sh", "echo v2\n");
    git(
        repo.path(),
        &["commit", "-qam", "strip Own claim and edit adapter"],
    );

    let stripped = prove(repo.path(), ProveOptions::default());
    assert_eq!(stripped.exit_code, EXIT_NOT_PROVED);
    let rec = stripped.receipt.unwrap();
    assert_reason(&rec, "[native-only-real-host-required]");
    assert_reason(&rec, "src/own_adapter.sh");

    // 2. A check classified as real-host via `scope: "integration"` (no `tier`) satisfies the floor.
    write_file(repo.path(), "prompts/own-adapter.prompt.md", base_prompt);
    write_file(
        repo.path(),
        "pdd.json",
        r#"{"verify":{"test":"true","checks":[{"id":"own-int","scope":"integration","when":["src/own_adapter.sh"],"run":"sh src/own_adapter.sh"}]}}"#,
    );
    let via_scope = prove(
        repo.path(),
        ProveOptions {
            trust_worktree: true,
            ..ProveOptions::default()
        },
    );
    assert_eq!(via_scope.exit_code, EXIT_PROVED);
    let via_scope_rec = via_scope.receipt.unwrap();
    assert_eq!(
        via_scope_rec["proofTiers"]["realHost"]["status"],
        json!("Proved")
    );
    assert_eq!(
        via_scope_rec["nativeOnlyBoundaries"],
        json!([{"path": "src/own_adapter.sh", "prompts": ["prompts/own-adapter.prompt.md"], "covered": true}])
    );

    // 3. Owned non-UTF-8 binary file triggers the native-only floor cleanly without panicking.
    let bin_prompt = "---\nkind: native-only\nreason: Native firmware image.\nowns:\n  - firmware/image.bin\n---\n\n# Firmware\n\nBinary firmware.\n";
    let repo_bin = make_repo(&[
        ("pdd.json", r#"{"verify":{"test":"true"}}"#),
        ("prompts/firmware.prompt.md", bin_prompt),
        ("firmware/image.bin", "v1"),
    ]);
    git(repo_bin.path(), &["checkout", "-q", "-b", "bin-edit"]);
    fs::write(
        repo_bin.path().join("firmware/image.bin"),
        [0xff_u8, 0x00, 0xfe, 0x80, 0x01],
    )
    .unwrap();
    git(repo_bin.path(), &["add", "firmware/image.bin"]);
    git(repo_bin.path(), &["commit", "-qm", "update binary"]);
    let bin_out = prove(repo_bin.path(), ProveOptions::default());
    assert_eq!(bin_out.exit_code, EXIT_NOT_PROVED);
    let bin_rec = bin_out.receipt.unwrap();
    assert_eq!(
        bin_rec["nativeOnlyBoundaries"],
        json!([{"path": "firmware/image.bin", "prompts": ["prompts/firmware.prompt.md"], "covered": false}])
    );
    assert_reason(&bin_rec, "[native-only-real-host-required]");
}

#[cfg(unix)]
#[test]
fn unrelated_symlink_prompt_never_blocks_native_only_discovery() {
    use std::os::unix::fs::symlink;

    let repo = make_repo(&[
        ("pdd.json", r#"{"verify":{"test":"true"}}"#),
        ("src/app.sh", "echo v1\n"),
        ("notes/target.txt", "plain notes\n"),
    ]);
    // Commit a tracked symlink ending in `.prompt.md` on main so BOTH merge-base and working-tree
    // snapshots encounter a mode-120000 symlink entry during native-only discovery.
    symlink("target.txt", repo.path().join("notes/link.prompt.md")).unwrap();
    git(repo.path(), &["add", "notes/link.prompt.md"]);
    git(
        repo.path(),
        &["commit", "-qm", "add tracked symlink prompt"],
    );

    git(repo.path(), &["checkout", "-q", "-b", "symlink-test"]);
    write_file(repo.path(), "src/app.sh", "echo v2\n");
    git(repo.path(), &["add", "src/app.sh"]);
    git(repo.path(), &["commit", "-qm", "edit app"]);

    let out = prove(repo.path(), ProveOptions::default());
    assert_eq!(out.exit_code, EXIT_PROVED, "{:?}", out.receipt);
}

#[test]
fn native_only_detected_past_4kb_in_both_snapshots() {
    // 1. Prompt with >5 KiB of prose before its `## Runtime interface` JSON block (`"kind": "native-only"`).
    let padding = "Detailed runtime design note explaining behavior and limits.\n".repeat(100);
    let runtime_iface_prompt = format!(
        "# Runtime Seam\n\nOwns the runtime seam.\n\n{padding}\n## Runtime interface\n\n```json\n{{\"kind\":\"native-only\",\"reason\":\"Spawns local processes.\"}}\n```\n"
    );
    assert!(runtime_iface_prompt.len() > 5000);
    let repo = make_repo(&[
        ("pdd.json", r#"{"verify":{"test":"true"}}"#),
        ("prompts/seam.prompt.md", &runtime_iface_prompt),
        ("src/seam.sh", "# Prompt: prompts/seam.prompt.md\necho v1\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "past-4kb"]);
    write_file(
        repo.path(),
        "src/seam.sh",
        "# Prompt: prompts/seam.prompt.md\necho v2\n",
    );
    git(repo.path(), &["commit", "-qam", "edit seam"]);

    let out = prove(repo.path(), ProveOptions::default());
    assert_eq!(out.exit_code, EXIT_NOT_PROVED);
    let rec = out.receipt.unwrap();
    assert_reason(&rec, "[native-only-real-host-required]");
    assert_reason(&rec, "src/seam.sh");

    // Stripping the >4 KiB Runtime interface block on the branch still enforces merge-base floor!
    write_file(
        repo.path(),
        "prompts/seam.prompt.md",
        "# Runtime Seam\n\nPlain checkable prompt.\n",
    );
    let stripped = prove(repo.path(), ProveOptions::default());
    assert_eq!(stripped.exit_code, EXIT_NOT_PROVED);
    assert_reason(
        &stripped.receipt.unwrap(),
        "[native-only-real-host-required]",
    );

    // 2. Prompt with >5 KiB of YAML `owns:` before `kind: native-only`.
    let many_owns = (0..180)
        .map(|i| format!("  - assets/item_{i:03}_extra_long_segment_path.bin"))
        .collect::<Vec<_>>()
        .join("\n");
    let long_fm_prompt = format!(
        "---\nowns:\n{many_owns}\n  - src/deep_native.sh\nkind: native-only\nreason: Large native owns list.\n---\n\n# Deep native\n\nNative assets.\n"
    );
    assert!(long_fm_prompt.find("kind: native-only").unwrap() > 5000);
    let repo2 = make_repo(&[
        ("pdd.json", r#"{"verify":{"test":"true"}}"#),
        ("prompts/deep.prompt.md", &long_fm_prompt),
        ("src/deep_native.sh", "echo v1\n"),
    ]);
    git(repo2.path(), &["checkout", "-q", "-b", "long-fm"]);
    write_file(repo2.path(), "src/deep_native.sh", "echo v2\n");
    git(repo2.path(), &["commit", "-qam", "edit deep native"]);

    let out2 = prove(repo2.path(), ProveOptions::default());
    assert_eq!(out2.exit_code, EXIT_NOT_PROVED);
    assert_reason(&out2.receipt.unwrap(), "[native-only-real-host-required]");

    // 3. Working-tree-only >5 KiB native-only prompt added on branch (absent at merge base).
    let repo3 = make_repo(&[
        ("pdd.json", r#"{"verify":{"test":"true"}}"#),
        ("src/new_native.sh", "echo v1\n"),
    ]);
    git(repo3.path(), &["checkout", "-q", "-b", "wt-only-past-4kb"]);
    write_file(
        repo3.path(),
        "prompts/wt_seam.prompt.md",
        &runtime_iface_prompt,
    );
    write_file(
        repo3.path(),
        "src/new_native.sh",
        "# Prompt: prompts/wt_seam.prompt.md\necho v2\n",
    );
    git(
        repo3.path(),
        &["add", "prompts/wt_seam.prompt.md", "src/new_native.sh"],
    );
    git(
        repo3.path(),
        &["commit", "-qm", "add >4kb native-only prompt on branch"],
    );

    let out3 = prove(repo3.path(), ProveOptions::default());
    assert_eq!(out3.exit_code, EXIT_NOT_PROVED);
    let rec3 = out3.receipt.unwrap();
    assert_reason(&rec3, "[native-only-real-host-required]");
    assert_reason(&rec3, "src/new_native.sh");

    // 4. Oversized merge-base `.prompt.md` (>2 MiB) fails closed with `[native-only-discovery-failed]`
    // even if shrunk on the branch so working-tree `pdd lint` passes.
    let oversized = format!("# Huge\n\n{}\n", "x".repeat(2 * 1024 * 1024 + 64));
    let repo4 = make_repo(&[
        ("pdd.json", r#"{"verify":{"test":"true"}}"#),
        ("prompts/huge.prompt.md", &oversized),
        ("src/app.sh", "echo v1\n"),
    ]);
    git(
        repo4.path(),
        &["checkout", "-q", "-b", "oversized-base-prompt"],
    );
    write_file(
        repo4.path(),
        "prompts/huge.prompt.md",
        "# Huge\n\nShrunk on branch.\n",
    );
    write_file(repo4.path(), "src/app.sh", "echo v2\n");
    git(
        repo4.path(),
        &["add", "prompts/huge.prompt.md", "src/app.sh"],
    );
    git(
        repo4.path(),
        &["commit", "-qm", "shrink oversized prompt and edit app"],
    );

    let out4 = prove(repo4.path(), ProveOptions::default());
    assert_eq!(out4.exit_code, EXIT_NOT_PROVED);
    assert_reason(&out4.receipt.unwrap(), "[native-only-discovery-failed]");

    // 5. Invalid UTF-8 merge-base `.prompt.md` (with ASCII native-only frontmatter) fails closed
    // even if replaced with clean Markdown on the branch so working-tree `pdd lint` passes.
    let repo5 = make_repo(&[
        ("pdd.json", r#"{"verify":{"test":"true"}}"#),
        ("src/app.sh", "echo v1\n"),
    ]);
    let mut bad_prompt = b"---\nkind: native-only\n---\n# Native\n\nOwns src/app.sh.\n".to_vec();
    bad_prompt.push(0xff);
    fs::create_dir_all(repo5.path().join("prompts")).unwrap();
    fs::write(repo5.path().join("prompts/bad.prompt.md"), bad_prompt).unwrap();
    git(repo5.path(), &["add", "prompts/bad.prompt.md"]);
    git(
        repo5.path(),
        &["commit", "-qm", "add non-utf8 prompt on main"],
    );
    git(
        repo5.path(),
        &["checkout", "-q", "-b", "replace-bad-prompt"],
    );
    write_file(
        repo5.path(),
        "prompts/bad.prompt.md",
        "# Native\n\nReplaced with plain Markdown.\n",
    );
    write_file(repo5.path(), "src/app.sh", "echo v2\n");
    git(
        repo5.path(),
        &["add", "prompts/bad.prompt.md", "src/app.sh"],
    );
    git(
        repo5.path(),
        &["commit", "-qm", "replace prompt and edit app"],
    );

    let out5 = prove(repo5.path(), ProveOptions::default());
    assert_eq!(out5.exit_code, EXIT_NOT_PROVED);
    assert_reason(&out5.receipt.unwrap(), "[native-only-discovery-failed]");
}

#[test]
fn native_only_partial_coverage_trust_worktree_delete_required_tiers_base_and_midrun_mutation() {
    // 1. Two native-only files with real-host check covering ONLY one -> still Not proved, naming only uncovered.
    let repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","checks":[{"id":"usb-real","tier":"real-host","when":["native/usb.sh"],"run":"true"}]}}"#,
        ),
        (
            "prompts/hw.prompt.md",
            "---\nkind: native-only\nreason: Hardware devices.\n---\n\n# Hardware\n\nOwns native/usb.sh and native/ble.sh.\n",
        ),
        ("native/usb.sh", "# Prompt: prompts/hw.prompt.md\necho usb1\n"),
        ("native/ble.sh", "# Prompt: prompts/hw.prompt.md\necho ble1\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "partial-cov"]);
    write_file(
        repo.path(),
        "native/usb.sh",
        "# Prompt: prompts/hw.prompt.md\necho usb2\n",
    );
    write_file(
        repo.path(),
        "native/ble.sh",
        "# Prompt: prompts/hw.prompt.md\necho ble2\n",
    );
    git(repo.path(), &["commit", "-qam", "edit both native files"]);
    let out = prove(repo.path(), ProveOptions::default());
    assert_eq!(out.exit_code, EXIT_NOT_PROVED);
    let rec = out.receipt.unwrap();
    assert_reason(&rec, "[native-only-real-host-required]");
    assert_reason(&rec, "native/ble.sh");
    let reasons = rec["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|v| v.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        !reasons.contains("native/usb.sh"),
        "covered file must not be listed: {reasons}"
    );

    // 2. Deleting a native-only file under --trust-worktree still enforces merge-base ownership.
    git(repo.path(), &["checkout", "-q", "main"]);
    git(repo.path(), &["checkout", "-q", "-b", "delete-under-wt"]);
    git(repo.path(), &["rm", "-q", "native/ble.sh"]);
    git(repo.path(), &["commit", "-qm", "delete native ble"]);
    let del_wt = prove(
        repo.path(),
        ProveOptions {
            trust_worktree: true,
            ..Default::default()
        },
    );
    assert_eq!(del_wt.exit_code, EXIT_NOT_PROVED);
    assert_reason(&del_wt.receipt.unwrap(), "[native-only-real-host-required]");

    // 3. Removing verify.required_tiers on a branch triggers [trust-base-verify-config] and blocks
    // commands; native-only discovery (even with a discoverable native-only owner AND an oversized
    // merge-base prompt) and required_tiers checks must both be skipped cleanly.
    let oversized_base = format!("# Huge\n\n{}\n", "x".repeat(2 * 1024 * 1024 + 64));
    let repo_rt = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","required_tiers":["simulated","real-host"]}}"#,
        ),
        (
            "prompts/native.prompt.md",
            "---\nkind: native-only\nowns:\n  - src/app.sh\n---\n# Native\n",
        ),
        ("prompts/huge_base.prompt.md", &oversized_base),
        ("src/app.sh", "echo v1\n"),
    ]);
    git(
        repo_rt.path(),
        &["checkout", "-q", "-b", "strip-required-tiers"],
    );
    write_file(repo_rt.path(), "pdd.json", r#"{"verify":{"test":"true"}}"#);
    write_file(
        repo_rt.path(),
        "prompts/huge_base.prompt.md",
        "# Huge\n\nShrunk on branch so working-tree lint passes.\n",
    );
    write_file(repo_rt.path(), "src/app.sh", "echo v2\n");
    git(
        repo_rt.path(),
        &["commit", "-qam", "try stripping required_tiers"],
    );
    let rt_out = prove(repo_rt.path(), ProveOptions::default());
    assert_eq!(rt_out.exit_code, EXIT_NOT_PROVED);
    let rt_rec = rt_out.receipt.unwrap();
    assert_reason(&rt_rec, "[trust-base-verify-config]");
    assert!(
        rt_rec.get("nativeOnlyBoundaries").is_none(),
        "blocked commands must omit nativeOnlyBoundaries: {rt_rec}"
    );
    let rt_reasons = rt_rec["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|v| v.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(!rt_reasons.contains("[required-tier-not-proved]"));
    assert!(!rt_reasons.contains("[native-only-discovery-failed]"));

    // 4. A verification command mutating ownership headers mid-run cannot bypass the pre-command snapshot.
    let repo_mut = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"printf 'echo stripped\n' > native/driver.sh"}}"#,
        ),
        (
            "prompts/driver.prompt.md",
            "---\nkind: native-only\nreason: Kernel driver.\n---\n\n# Driver\n\nKernel driver.\n",
        ),
        (
            "native/driver.sh",
            "# Prompt: prompts/driver.prompt.md\necho v1\n",
        ),
    ]);
    git(repo_mut.path(), &["checkout", "-q", "-b", "midrun-mutate"]);
    write_file(
        repo_mut.path(),
        "native/driver.sh",
        "# Prompt: prompts/driver.prompt.md\necho v2\n",
    );
    git(repo_mut.path(), &["commit", "-qam", "edit driver"]);
    let mut_out = prove(
        repo_mut.path(),
        ProveOptions {
            trust_worktree: true,
            ..Default::default()
        },
    );
    assert_eq!(mut_out.exit_code, EXIT_NOT_PROVED);
    assert_reason(
        &mut_out.receipt.unwrap(),
        "[native-only-real-host-required]",
    );
}

#[test]
fn native_only_ignores_fixture_prompts_and_honors_base_trusted_lint_ignore_paths() {
    let real_native_prompt =
        "---\nkind: native-only\nreason: Real host boundary.\n---\n\n# Real host\n\nReal native adapter.\n";
    let fixture_native_prompt =
        "---\nkind: native-only\nreason: Fixture adapter.\nowns:\n  - src/worker.mjs\n---\n\n# Fixture worker\n\nThin native-only adapter implemented in `src/worker.mjs`.\n";
    let custom_leak_prompt =
        "---\nkind: native-only\nreason: Ignored sample.\nowns:\n  - src/plain.sh\n---\n\n# Custom sample\n";
    let repo = make_repo(&[
        (
            "pdd.json",
            r#"{"lint":{"ignore_paths":["custom_samples/**"]},"verify":{"test":"true"}}"#,
        ),
        ("prompts/real.prompt.md", real_native_prompt),
        ("src/real.sh", "# Prompt: prompts/real.prompt.md\necho v1\n"),
        ("src/worker.mjs", "export const v = 1;\n"),
        ("src/plain.sh", "echo plain v1\n"),
        (
            "test/fixtures/evidence/native-ports/prompts/worker.prompt.md",
            fixture_native_prompt,
        ),
        (
            "test/fixtures/bad/prompts/bad_owns.prompt.md",
            "---\nkind: native-only\nowns:\n  - ../escape.sh\n---\n# Bad owns\n",
        ),
        ("custom_samples/leak.prompt.md", custom_leak_prompt),
    ]);
    // Commit a genuine non-UTF-8 fixture prompt (matching prompt-runtime's unreadable lint fixture)
    // and an unreadable prompt under lint.ignore_paths.
    fs::create_dir_all(
        repo.path()
            .join("tests/parity/cases/ws12/fixtures/lint-scenario-unreadable"),
    )
    .unwrap();
    fs::write(
        repo.path()
            .join("tests/parity/cases/ws12/fixtures/lint-scenario-unreadable/helper.prompt.md"),
        [0xffu8, 0xfe, b'#', b' ', b'H', b'\n'],
    )
    .unwrap();
    fs::write(
        repo.path().join("custom_samples/unreadable.prompt.md"),
        [0xffu8, 0xfe],
    )
    .unwrap();
    git(repo.path(), &["add", "."]);
    git(repo.path(), &["commit", "-qm", "add unreadable fixtures"]);

    // 1. Editing src/worker.mjs and src/plain.sh must succeed (exit 0): fixtures and base-trusted
    //    lint.ignore_paths must neither error discovery nor leak native-only ownership.
    git(repo.path(), &["checkout", "-q", "-b", "ordinary-edit"]);
    write_file(repo.path(), "src/worker.mjs", "export const v = 2;\n");
    write_file(repo.path(), "src/plain.sh", "echo plain v2\n");
    git(repo.path(), &["commit", "-qam", "edit ordinary files"]);

    let out_ok = prove(repo.path(), ProveOptions::default());
    assert_eq!(out_ok.exit_code, EXIT_PROVED, "{:?}", out_ok.receipt);
    let rec_ok = out_ok.receipt.unwrap();
    assert_eq!(rec_ok["outcome"], "Proved");
    assert!(
        rec_ok.get("nativeOnlyBoundaries").is_none(),
        "fixture/ignored prompts must not populate nativeOnlyBoundaries: {rec_ok}"
    );

    // 2. Editing the real native-only boundary file still enforces exit 3.
    write_file(
        repo.path(),
        "src/real.sh",
        "# Prompt: prompts/real.prompt.md\necho v2\n",
    );
    git(
        repo.path(),
        &["commit", "-qam", "edit real native boundary"],
    );

    let out_native = prove(repo.path(), ProveOptions::default());
    assert_eq!(
        out_native.exit_code, EXIT_NOT_PROVED,
        "{:?}",
        out_native.receipt
    );
    let rec_native = out_native.receipt.unwrap();
    assert_reason(&rec_native, "[native-only-real-host-required]");
    assert_eq!(
        rec_native["nativeOnlyBoundaries"],
        json!([{"path": "src/real.sh", "prompts": ["prompts/real.prompt.md"], "covered": false}])
    );

    // 3. A branch adding prompts/real.prompt.md to lint.ignore_paths cannot bypass under --trust-base.
    write_file(
        repo.path(),
        "pdd.json",
        r#"{"lint":{"ignore_paths":["custom_samples/**","prompts/real.prompt.md"]},"verify":{"test":"true"}}"#,
    );
    git(repo.path(), &["commit", "-qam", "try ignore_paths bypass"]);

    let out_bypass = prove(repo.path(), ProveOptions::default());
    assert_eq!(
        out_bypass.exit_code, EXIT_NOT_PROVED,
        "{:?}",
        out_bypass.receipt
    );
    let rec_bypass = out_bypass.receipt.unwrap();
    assert_reason(&rec_bypass, "[lint-config-untrusted]");
}
