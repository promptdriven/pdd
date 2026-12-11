//! Clean v2 integration test suite for `pdd-prove`:
//! - Tracked-only default diff (`#3948`) & `--include-untracked` opt-in
//! - Zero denylist guessing on `verify/*.sh` / `.github/**` (`#3827`)
//! - Diff-scoped offline lint
//! - `verify.checks[]` & alias `verify.paths[]`, declarative `tier` metadata, `verify.test_paths`, `verify.formal_command`
//! - Clean `--focused` (bare) and `--focused <cmd>` execution
//! - Default merge-base trust (`--trust-base` explicit alias; `--trust-worktree` opt-out that still refuses `Proved` on untrusted `verify` / `trust_files`)
//! - `--require-clean` & dirty-worktree warnings
//! - Wall-clock timeout, exit `126/127`, and signal (`128+N`) classification
//! - Bug-contrast mode with `--exact-base` / `--no-overlay` (`#3941`) and `--expect-match`

use pdd_prove::{
    run_prove_with_options, ProveOptions, ProveOutput, ProveRequest, EXIT_FAILED, EXIT_NOT_PROVED,
    EXIT_PROVED, EXIT_USAGE, OUTCOME_FAILED, OUTCOME_PROVED,
};
use serde_json::json;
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
    assert_eq!(
        rec["testSkippedReason"],
        json!("no touched files matched verify.test_paths")
    );

    // Editing a file matching `verify.test_paths` runs `verify.test` (which exits 42 -> Failed).
    write_file(repo.path(), "crates/lib.rs", "fn a() { let _ = 1; }\n");
    git(repo.path(), &["add", "-A"]);
    git(repo.path(), &["commit", "-q", "-m", "touch crate"]);

    let out2 = prove(repo.path(), ProveOptions::default());
    assert_eq!(out2.exit_code, EXIT_FAILED);
    assert_eq!(out2.receipt.unwrap()["test"]["exitCode"], json!(42));
}

#[test]
fn focused_requires_evidence_for_changed_tests_and_allows_explicit_focused_cmd() {
    let repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"exit 99","checks":[{"id":"src-check","when":["src/**"],"run":"true"}]}}"#,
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

    // 1. Bare `--focused` MUST fail closed (exit 3) when a changed test file is skipped
    //    and no executed check covers it (even if `src-check` passed).
    let out_bare = prove(
        repo.path(),
        ProveOptions {
            focused: true,
            ..Default::default()
        },
    );
    assert_eq!(out_bare.exit_code, EXIT_NOT_PROVED);
    let rec_bare = out_bare.receipt.unwrap();
    assert!(rec_bare["test"].is_null());
    assert_eq!(
        rec_bare["unverifiedChangedTests"],
        json!(["tests/test_app.py"])
    );
    assert!(rec_bare["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r
            .as_str()
            .unwrap_or("")
            .contains("[unverified-changed-tests]")));

    // 2. Under default merge-base trust (and explicit `--trust-base`), custom `--focused <cmd>`
    //    overrides are rejected fail-closed.
    for opts in [
        ProveOptions {
            focused: true,
            focused_command: Some("true".to_string()),
            ..Default::default()
        },
        ProveOptions {
            focused: true,
            focused_command: Some("true".to_string()),
            trust_base: true,
            ..Default::default()
        },
    ] {
        let out_tb_cmd = prove(repo.path(), opts);
        assert_eq!(out_tb_cmd.exit_code, EXIT_NOT_PROVED);
        assert!(out_tb_cmd.receipt.unwrap()["notProvedReasons"]
            .as_array()
            .unwrap()
            .iter()
            .any(|r| r
                .as_str()
                .unwrap_or("")
                .contains("[trust-base-focused-command]")));
    }

    // 3. Explicit `--trust-worktree --focused <cmd>` runs the developer's command cleanly
    //    without shell lexing for local iteration.
    let out_cmd = prove(
        repo.path(),
        ProveOptions {
            focused: true,
            focused_command: Some("echo running-custom-wrapper && true".to_string()),
            trust_worktree: true,
            ..Default::default()
        },
    );
    assert_eq!(
        out_cmd.exit_code, EXIT_PROVED,
        "receipt={:?}",
        out_cmd.receipt
    );
    let rec_cmd = out_cmd.receipt.unwrap();
    assert_eq!(rec_cmd["test"]["focused"], json!(true));
    assert_eq!(rec_cmd["test"]["ok"], json!(true));
    assert_eq!(rec_cmd["trustBase"], json!(false));
    assert_eq!(rec_cmd["trustWorktree"], json!(true));

    // 4a. A no-op check (`"run": "true"`) whose `when` globs match `tests/test_app.py` MUST NOT
    //     count as verifying the changed test file under bare `--focused`!
    let noop_repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"exit 99","checks":[{"id":"src-and-tests","when":["src/**","tests/**"],"run":"true"}]}}"#,
        ),
        ("src/app.py", "x = 1\n"),
        ("tests/test_app.py", "def test_a(): pass\n"),
    ]);
    git(noop_repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(noop_repo.path(), "src/app.py", "x = 2\n");
    write_file(
        noop_repo.path(),
        "tests/test_app.py",
        "def test_a(): assert 1 == 1\n",
    );
    git(noop_repo.path(), &["add", "-A"]);
    git(
        noop_repo.path(),
        &["commit", "-q", "-m", "update app and test"],
    );
    let out_noop = prove(
        noop_repo.path(),
        ProveOptions {
            focused: true,
            ..Default::default()
        },
    );
    assert_eq!(out_noop.exit_code, EXIT_NOT_PROVED);
    let rec_noop = out_noop.receipt.unwrap();
    assert_eq!(
        rec_noop["unverifiedChangedTests"],
        json!(["tests/test_app.py"])
    );
    assert!(rec_noop["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r
            .as_str()
            .unwrap_or("")
            .contains("[unverified-changed-tests]")));

    // 4b. When a real test-executing check on merge-base explicitly covers `tests/test_app.py`,
    //     bare `--focused` proves.
    let covered_repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"exit 99","checks":[{"id":"src-and-tests","when":["src/**","tests/**"],"run":"sh scripts/run_tests.sh"}]}}"#,
        ),
        ("scripts/run_tests.sh", "#!/bin/sh\nexit 0\n"),
        ("src/app.py", "x = 1\n"),
        ("tests/test_app.py", "def test_a(): pass\n"),
    ]);
    git(covered_repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(covered_repo.path(), "src/app.py", "x = 2\n");
    write_file(
        covered_repo.path(),
        "tests/test_app.py",
        "def test_a(): assert 1 == 1\n",
    );
    git(covered_repo.path(), &["add", "-A"]);
    git(
        covered_repo.path(),
        &["commit", "-q", "-m", "update app and test"],
    );
    let out_covered = prove(
        covered_repo.path(),
        ProveOptions {
            focused: true,
            ..Default::default()
        },
    );
    assert_eq!(
        out_covered.exit_code, EXIT_PROVED,
        "receipt={:?}",
        out_covered.receipt
    );

    // 5. Bare `--focused` with zero matched checks on changed code fails closed.
    let none_repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","checks":[{"id":"ui-only","when":["ui/**"],"run":"true"}]}}"#,
        ),
        ("src/app.py", "x = 1\n"),
    ]);
    git(none_repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(none_repo.path(), "src/app.py", "x = 2\n");
    git(none_repo.path(), &["add", "-A"]);
    git(none_repo.path(), &["commit", "-q", "-m", "update app"]);
    let out_none = prove(
        none_repo.path(),
        ProveOptions {
            focused: true,
            ..Default::default()
        },
    );
    assert_eq!(out_none.exit_code, EXIT_NOT_PROVED);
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
fn default_merge_base_trust_enforces_verify_config_and_trust_files_while_trust_worktree_refuses_proved(
) {
    let repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"sh scripts/test.sh","trust_files":["scripts/**","package.json"]}}"#,
        ),
        ("scripts/test.sh", "#!/bin/sh\nexit 0\n"),
        ("src/app.txt", "v1\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "feat"]);

    // 1. Clean edit to src/app.txt passes BOTH default and explicit `--trust-base`.
    write_file(repo.path(), "src/app.txt", "v2\n");
    git(repo.path(), &["add", "-A"]);
    git(repo.path(), &["commit", "-q", "-m", "edit src"]);
    let out_clean_default = prove(repo.path(), ProveOptions::default());
    assert_eq!(out_clean_default.exit_code, EXIT_PROVED);
    let rec_clean = out_clean_default.receipt.unwrap();
    assert_eq!(rec_clean["trustBase"], json!(true));
    assert_eq!(rec_clean["trustWorktree"], json!(false));

    assert_eq!(
        prove(
            repo.path(),
            ProveOptions {
                trust_base: true,
                ..Default::default()
            }
        )
        .exit_code,
        EXIT_PROVED
    );

    // 2. Editing a declared `verify.trust_files` script:
    //    - default mode (and explicit `--trust-base`) withholds execution and returns Not proved (exit 3)
    //    - `--trust-worktree` executes locally for iteration, but STILL returns Not proved (exit 3)
    write_file(
        repo.path(),
        "scripts/test.sh",
        "#!/bin/sh\necho tampered > ran.txt\nexit 0\n",
    );
    git(repo.path(), &["add", "-A"]);
    git(repo.path(), &["commit", "-q", "-m", "edit trusted script"]);

    for opts in [
        ProveOptions::default(),
        ProveOptions {
            trust_base: true,
            ..Default::default()
        },
    ] {
        let out_trusted = prove(repo.path(), opts);
        assert_eq!(out_trusted.exit_code, EXIT_NOT_PROVED);
        assert!(
            !repo.path().join("ran.txt").exists(),
            "untrusted script must not execute under default merge-base trust"
        );
        let rec_t = out_trusted.receipt.unwrap();
        assert_eq!(rec_t["trustBase"], json!(true));
        assert_eq!(rec_t["trustWorktree"], json!(false));
        assert_eq!(rec_t["untrustedFiles"], json!(["scripts/test.sh"]));
        assert!(rec_t["notProvedReasons"]
            .as_array()
            .unwrap()
            .iter()
            .any(|r| r.as_str().unwrap_or("").contains("[trust-base-files]")));
    }

    // Opt-out `--trust-worktree` runs locally for developer iteration, yet STILL refuses Proved.
    let out_wt = prove(
        repo.path(),
        ProveOptions {
            trust_worktree: true,
            ..Default::default()
        },
    );
    assert_eq!(
        out_wt.exit_code, EXIT_NOT_PROVED,
        "receipt={:?}",
        out_wt.receipt
    );
    assert!(
        repo.path().join("ran.txt").exists(),
        "--trust-worktree should execute local command for iteration"
    );
    let rec_wt = out_wt.receipt.unwrap();
    assert_eq!(rec_wt["trustBase"], json!(false));
    assert_eq!(rec_wt["trustWorktree"], json!(true));
    assert_eq!(rec_wt["test"]["ok"], json!(true));
    assert_eq!(rec_wt["untrustedFiles"], json!(["scripts/test.sh"]));
    assert!(rec_wt["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r.as_str().unwrap_or("").contains("[trust-worktree-files]")));

    // 3. Editing `pdd.json` `verify` fails closed under default, `--trust-base`, and `--trust-worktree`.
    write_file(repo.path(), "pdd.json", r#"{"verify":{"test":"true"}}"#);
    let out_cfg = prove(repo.path(), ProveOptions::default());
    assert_eq!(out_cfg.exit_code, EXIT_NOT_PROVED);
    assert!(out_cfg.receipt.unwrap()["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r
            .as_str()
            .unwrap_or("")
            .contains("[trust-base-verify-config]")));

    // 4. Combining `--trust-base` and `--trust-worktree` is rejected with exit 2 (usage error).
    let out_conflict = prove(
        repo.path(),
        ProveOptions {
            trust_base: true,
            trust_worktree: true,
            ..Default::default()
        },
    );
    assert_eq!(out_conflict.exit_code, EXIT_USAGE);
    assert_eq!(out_conflict.outcome, OUTCOME_FAILED);
    assert!(out_conflict.receipt.is_none());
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
fn focused_rejects_cargo_lib_doc_and_non_test_checks_for_changed_rust_integration_tests() {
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
            "mismatched-target",
            "cargo test --locked -p demo --test other_suite",
        ),
    ] {
        let cfg = format!(
            r#"{{"verify":{{"test":"exit 99","checks":[{{"id":"chk","when":["crates/**"],"run":"{cmd}"}}]}}}}"#
        );
        let out = run_focused(&cfg);
        assert_eq!(
            out.exit_code, EXIT_NOT_PROVED,
            "{label} (`{cmd}`) must not verify changed integration test: {:?}",
            out.receipt
        );
        let rec = out.receipt.unwrap();
        assert_eq!(
            rec["unverifiedChangedTests"],
            json!(["crates/demo/tests/integration.rs"]),
            "{label}"
        );
        assert!(
            rec["notProvedReasons"].as_array().unwrap().iter().any(|r| r
                .as_str()
                .unwrap_or("")
                .contains("[unverified-changed-tests]")),
            "{label}: {:?}",
            rec["notProvedReasons"]
        );
    }

    for (label, cmd) in [
        (
            "matching-target",
            "cargo test --locked -p demo --test integration",
        ),
        ("full-workspace", "cargo test --locked --workspace"),
    ] {
        let cfg = format!(
            r#"{{"verify":{{"test":"exit 99","checks":[{{"id":"chk","when":["crates/**"],"run":"{cmd}"}}]}}}}"#
        );
        let out = run_focused(&cfg);
        assert_eq!(
            out.exit_code, EXIT_PROVED,
            "{label} (`{cmd}`) should verify changed integration test: {:?}",
            out.receipt
        );
    }
}

#[test]
fn focused_rejects_uncovered_code_files_and_deleted_test_files() {
    // 1. Editing matched `src/a.py` + unmatched `src/b.py` must return NotProved under bare `--focused`.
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
        "receipt={:?}",
        out_partial.receipt
    );
    let rec_p = out_partial.receipt.unwrap();
    assert_eq!(rec_p["uncoveredFocusedFiles"], json!(["src/b.py"]));
    assert!(rec_p["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r
            .as_str()
            .unwrap_or("")
            .contains("[focused-uncovered-files]")));

    // 2. A commit that ONLY deletes a test file MUST NOT pass bare `--focused` as Proved,
    //    even if a check matches `tests/**`.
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
        out_del_focused.exit_code, EXIT_NOT_PROVED,
        "deleting a test file must fail closed under bare --focused: {:?}",
        out_del_focused.receipt
    );
    let rec_d = out_del_focused.receipt.unwrap();
    assert_eq!(
        rec_d["unverifiedChangedTests"],
        json!(["tests/test_app.py"])
    );
    assert!(rec_d["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r
            .as_str()
            .unwrap_or("")
            .contains("[unverified-changed-tests]")));

    // Running full `pdd prove` (without `--focused`) executes `verify.test` and proves.
    let out_del_full = prove(del_repo.path(), ProveOptions::default());
    assert_eq!(
        out_del_full.exit_code, EXIT_PROVED,
        "receipt={:?}",
        out_del_full.receipt
    );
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

    // 2. Invalid JSON on merge-base, even when fixed in working tree, fails closed under default
    //    merge-base trust AND explicit `--trust-base`, reporting merge-base `active_verify.errors()`.
    //    Under `--trust-worktree`, it executes the branch command for local iteration but STILL
    //    returns `Not proved` because merge-base `pdd.json` is invalid.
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

    for opts in [
        ProveOptions::default(),
        ProveOptions {
            trust_base: true,
            ..Default::default()
        },
    ] {
        let out_inv_tb = prove(invalid_repo.path(), opts);
        assert_eq!(
            out_inv_tb.exit_code, EXIT_FAILED,
            "receipt={:?}",
            out_inv_tb.receipt
        );
        let rec_inv_tb = out_inv_tb.receipt.unwrap();
        assert!(rec_inv_tb["test"].is_null());
        assert!(
            rec_inv_tb["configErrors"]
                .as_array()
                .is_some_and(|errs| errs
                    .iter()
                    .any(|e| e.as_str().unwrap_or("").contains("invalid JSON"))),
            "expected merge-base invalid JSON error in configErrors: {rec_inv_tb:?}"
        );
        assert!(rec_inv_tb["notProvedReasons"]
            .as_array()
            .unwrap()
            .iter()
            .any(|r| r
                .as_str()
                .unwrap_or("")
                .contains("[trust-base-verify-config]")));
        assert!(
            !invalid_repo.path().join("ran_fallback.txt").exists(),
            "invalid merge-base pdd.json must not execute commands under merge-base trust"
        );
    }

    let out_inv_wt = prove(
        invalid_repo.path(),
        ProveOptions {
            trust_worktree: true,
            ..Default::default()
        },
    );
    assert_eq!(
        out_inv_wt.exit_code, EXIT_NOT_PROVED,
        "receipt={:?}",
        out_inv_wt.receipt
    );
    assert!(invalid_repo.path().join("ran_fallback.txt").exists());
    assert!(out_inv_wt.receipt.unwrap()["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r
            .as_str()
            .unwrap_or("")
            .contains("[trust-worktree-verify-config]")));

    // 3. Unreadable `pdd.json` (non-UTF8 bytes, cross-platform) fails closed under default
    //    merge-base trust AND under `--trust-worktree`, never falling back to `detect_repo_test_command`.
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

    let out_bin_default = prove(bad_utf8_repo.path(), ProveOptions::default());
    assert!(
        matches!(out_bin_default.exit_code, EXIT_FAILED | EXIT_NOT_PROVED),
        "unreadable binary pdd.json under default merge-base trust must fail closed: {:?}",
        out_bin_default.receipt
    );
    let rec_bin_default = out_bin_default.receipt.unwrap();
    assert!(rec_bin_default["test"].is_null());
    assert!(rec_bin_default["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r
            .as_str()
            .unwrap_or("")
            .contains("[trust-base-verify-config]")));
    assert!(
        !bad_utf8_repo.path().join("ran_fallback.txt").exists(),
        "unreadable pdd.json must not fall back to detect_repo_test_command"
    );

    let out_bin_wt = prove(
        bad_utf8_repo.path(),
        ProveOptions {
            trust_worktree: true,
            ..Default::default()
        },
    );
    assert!(
        matches!(out_bin_wt.exit_code, EXIT_FAILED | EXIT_NOT_PROVED),
        "unreadable binary pdd.json under --trust-worktree must fail closed: {:?}",
        out_bin_wt.receipt
    );
    let rec_bin_wt = out_bin_wt.receipt.unwrap();
    assert!(rec_bin_wt["test"].is_null());
    assert!(rec_bin_wt["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r
            .as_str()
            .unwrap_or("")
            .contains("[verify-config-unreadable]")));
    assert!(
        !bad_utf8_repo.path().join("ran_fallback.txt").exists(),
        "unreadable pdd.json must not fall back to detect_repo_test_command"
    );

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

        for opts in [
            ProveOptions::default(),
            ProveOptions {
                trust_base: true,
                ..Default::default()
            },
        ] {
            let out_unr_tb = prove(sym_repo.path(), opts);
            assert!(
                matches!(out_unr_tb.exit_code, EXIT_FAILED | EXIT_NOT_PROVED),
                "unreadable merge-base pdd.json under merge-base trust must fail closed: {:?}",
                out_unr_tb.receipt
            );
            let rec_unr_tb = out_unr_tb.receipt.unwrap();
            assert!(rec_unr_tb["test"].is_null());
            assert!(rec_unr_tb["notProvedReasons"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r
                    .as_str()
                    .unwrap_or("")
                    .contains("[trust-base-verify-config]")));
            assert!(!sym_repo.path().join("ran_fallback.txt").exists());
        }

        let out_unr_wt = prove(
            sym_repo.path(),
            ProveOptions {
                trust_worktree: true,
                ..Default::default()
            },
        );
        assert!(
            matches!(out_unr_wt.exit_code, EXIT_FAILED | EXIT_NOT_PROVED),
            "unreadable symlink pdd.json under --trust-worktree must fail closed: {:?}",
            out_unr_wt.receipt
        );
        let rec_unr_wt = out_unr_wt.receipt.unwrap();
        assert!(rec_unr_wt["test"].is_null());
        assert!(rec_unr_wt["notProvedReasons"]
            .as_array()
            .unwrap()
            .iter()
            .any(|r| r
                .as_str()
                .unwrap_or("")
                .contains("[verify-config-unreadable]")));
        assert!(
            !sym_repo.path().join("ran_fallback.txt").exists(),
            "unreadable pdd.json must not fall back to detect_repo_test_command"
        );
    }
}

#[test]
fn default_merge_base_trust_blocks_pdd_json_verify_tampering_and_trust_worktree_refuses_proved() {
    // Opus exact tamper regression: base commit has `verify.test = "exit 1"`,
    // branch edits `src/app.py` AND rewrites `pdd.json` `verify.test` to `"exit 0"`.
    let repo = make_repo(&[
        ("pdd.json", r#"{"verify":{"test":"exit 1"}}"#),
        ("src/app.py", "x = 1\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(repo.path(), "src/app.py", "x = 2\n");
    write_file(repo.path(), "pdd.json", r#"{"verify":{"test":"exit 0"}}"#);
    git(repo.path(), &["add", "-A"]);
    git(
        repo.path(),
        &["commit", "-q", "-m", "edit app and tamper pdd.json"],
    );

    // 1. Default `pdd prove --base main` (trust_base: false, trust_worktree: false)
    //    MUST execute merge-base `verify.test` ("exit 1") and fail (never Proved).
    let out_default = prove(repo.path(), ProveOptions::default());
    assert_eq!(
        out_default.exit_code, EXIT_FAILED,
        "tampering pdd.json must never prove under default merge-base trust: {:?}",
        out_default.receipt
    );
    let rec_def = out_default.receipt.unwrap();
    assert_eq!(rec_def["trustBase"], json!(true));
    assert_eq!(rec_def["trustWorktree"], json!(false));
    assert_eq!(rec_def["test"]["command"], json!("exit 1"));
    assert_eq!(rec_def["test"]["exitCode"], json!(1));
    assert!(rec_def["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r
            .as_str()
            .unwrap_or("")
            .contains("[trust-base-verify-config]")));

    // 2. Explicit `--trust-worktree` executes working-tree `"exit 0"` for local iteration,
    //    but STILL returns Not proved (exit 3) because working-tree `verify` differs from base.
    let out_wt = prove(
        repo.path(),
        ProveOptions {
            trust_worktree: true,
            ..Default::default()
        },
    );
    assert_eq!(
        out_wt.exit_code, EXIT_NOT_PROVED,
        "--trust-worktree with tampered verify must return NotProved: {:?}",
        out_wt.receipt
    );
    let rec_wt = out_wt.receipt.unwrap();
    assert_eq!(rec_wt["trustBase"], json!(false));
    assert_eq!(rec_wt["trustWorktree"], json!(true));
    assert_eq!(rec_wt["test"]["command"], json!("exit 0"));
    assert_eq!(rec_wt["test"]["ok"], json!(true));
    assert!(rec_wt["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r
            .as_str()
            .unwrap_or("")
            .contains("[trust-worktree-verify-config]")));

    // 3. Base has NO `pdd.json` and branch adds a brand-new `pdd.json`:
    //    - default refuses to execute untrusted branch `pdd.json` and returns NotProved
    //    - `--trust-worktree` runs the new config locally but STILL returns NotProved
    let fresh_repo = make_repo(&[("src/app.py", "x = 1\n")]);
    git(fresh_repo.path(), &["checkout", "-q", "-b", "add-pdd"]);
    write_file(
        fresh_repo.path(),
        "pdd.json",
        r#"{"verify":{"test":"touch ran_branch_cfg.txt"}}"#,
    );
    write_file(fresh_repo.path(), "src/app.py", "x = 2\n");
    git(fresh_repo.path(), &["add", "-A"]);
    git(
        fresh_repo.path(),
        &["commit", "-q", "-m", "add branch-only pdd.json"],
    );

    let out_new_default = prove(fresh_repo.path(), ProveOptions::default());
    assert_eq!(
        out_new_default.exit_code, EXIT_NOT_PROVED,
        "receipt={:?}",
        out_new_default.receipt
    );
    assert!(
        !fresh_repo.path().join("ran_branch_cfg.txt").exists(),
        "branch-only pdd.json must not execute under default merge-base trust"
    );
    assert!(out_new_default.receipt.unwrap()["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r
            .as_str()
            .unwrap_or("")
            .contains("[trust-base-verify-config]")));

    let out_new_wt = prove(
        fresh_repo.path(),
        ProveOptions {
            trust_worktree: true,
            ..Default::default()
        },
    );
    assert_eq!(
        out_new_wt.exit_code, EXIT_NOT_PROVED,
        "receipt={:?}",
        out_new_wt.receipt
    );
    assert!(fresh_repo.path().join("ran_branch_cfg.txt").exists());
    assert!(out_new_wt.receipt.unwrap()["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r
            .as_str()
            .unwrap_or("")
            .contains("[trust-worktree-verify-config]")));
}

#[test]
fn uncovered_changed_code_outside_verify_test_paths_returns_not_proved() {
    // Codex false-green #1: `verify.test_paths` matches only `src/api/**`,
    // branch modifies `src/billing/calc.py` with zero matching `verify.checks`.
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
    assert_eq!(
        out.exit_code, EXIT_NOT_PROVED,
        "uncovered production code outside verify.test_paths must NEVER prove: {:?}",
        out.receipt
    );
    let rec = out.receipt.unwrap();
    assert!(rec["test"].is_null());
    assert_eq!(rec["uncoveredChangedFiles"], json!(["src/billing/calc.py"]));
    assert!(rec["notProvedReasons"].as_array().unwrap().iter().any(|r| r
        .as_str()
        .unwrap_or("")
        .contains("[uncovered-changed-files]")));

    // When a matching `verify.checks` entry covers `src/billing/**`, editing ONLY `src/billing/calc.py`
    // proves; adding an uncovered second code file `src/payments/charge.py` returns NotProved.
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
        "receipt={:?}",
        out_partial.receipt
    );
    let rec_partial = out_partial.receipt.unwrap();
    assert_eq!(
        rec_partial["uncoveredChangedFiles"],
        json!(["src/payments/charge.py"])
    );
    assert!(rec_partial["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r
            .as_str()
            .unwrap_or("")
            .contains("[uncovered-changed-files]")));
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

    // 2. Branch cannot bypass merge-base `verify.formal_command` by deleting it in `pdd.json`.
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
    let out_tamper = prove(fail_repo.path(), ProveOptions::default());
    assert_eq!(
        out_tamper.exit_code, EXIT_FAILED,
        "removing formal_command on branch must still run merge-base formal_command: {:?}",
        out_tamper.receipt
    );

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
