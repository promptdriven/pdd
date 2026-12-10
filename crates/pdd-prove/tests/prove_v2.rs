//! Clean v2 integration test suite for `pdd-prove`:
//! - Tracked-only default diff (`#3948`) & `--include-untracked` opt-in
//! - Zero denylist guessing on `verify/*.sh` / `.github/**` (`#3827`)
//! - Diff-scoped offline lint
//! - `verify.checks[]` & alias `verify.paths[]`, declarative `tier` metadata, `verify.test_paths`
//! - Clean `--focused` (bare) and `--focused <cmd>` execution
//! - Opt-in `--trust-base` mode (exact diff on `pdd.json` `verify` + `verify.trust_files[]`)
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
fn focused_bare_skips_repo_test_and_focused_cmd_runs_cleanly_without_shell_guards() {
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

    // Bare `--focused` skips repo-wide `verify.test` and runs matched checks cleanly.
    let out_bare = prove(
        repo.path(),
        ProveOptions {
            focused: true,
            ..Default::default()
        },
    );
    assert_eq!(out_bare.exit_code, EXIT_PROVED);
    let rec_bare = out_bare.receipt.unwrap();
    assert!(rec_bare["test"].is_null());
    assert_eq!(
        rec_bare["testSkippedReason"],
        json!("--focused skipped repo-wide verify.test")
    );

    // `--focused <cmd>` runs arbitrary shell command cleanly without lexing/tokenizer guards.
    let out_cmd = prove(
        repo.path(),
        ProveOptions {
            focused: true,
            focused_command: Some("echo running-custom-wrapper && true".to_string()),
            ..Default::default()
        },
    );
    assert_eq!(out_cmd.exit_code, EXIT_PROVED);
    let rec_cmd = out_cmd.receipt.unwrap();
    assert_eq!(rec_cmd["test"]["focused"], json!(true));
    assert_eq!(rec_cmd["test"]["ok"], json!(true));
}

#[test]
fn trust_base_mode_checks_verify_config_and_trust_files_while_default_runs_local_config() {
    let repo = make_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"sh scripts/test.sh","trust_files":["scripts/**","package.json"]}}"#,
        ),
        ("scripts/test.sh", "#!/bin/sh\nexit 0\n"),
        ("src/app.txt", "v1\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "feat"]);

    // 1. Clean edit to src/app.txt passes BOTH default and `--trust-base`.
    write_file(repo.path(), "src/app.txt", "v2\n");
    git(repo.path(), &["add", "-A"]);
    git(repo.path(), &["commit", "-q", "-m", "edit src"]);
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
    //    - default developer mode runs locally and passes (exit 0)
    //    - `--trust-base` mode withholds execution and reports Not proved (exit 3)
    write_file(
        repo.path(),
        "scripts/test.sh",
        "#!/bin/sh\necho tampered > ran.txt\nexit 0\n",
    );
    git(repo.path(), &["add", "-A"]);
    git(repo.path(), &["commit", "-q", "-m", "edit trusted script"]);

    let out_trusted = prove(
        repo.path(),
        ProveOptions {
            trust_base: true,
            ..Default::default()
        },
    );
    assert_eq!(out_trusted.exit_code, EXIT_NOT_PROVED);
    assert!(
        !repo.path().join("ran.txt").exists(),
        "untrusted script must not execute under --trust-base"
    );
    let rec_t = out_trusted.receipt.unwrap();
    assert_eq!(rec_t["trustBase"], json!(true));
    assert_eq!(rec_t["untrustedFiles"], json!(["scripts/test.sh"]));
    assert!(rec_t["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r.as_str().unwrap_or("").contains("[trust-base-files]")));

    // Default mode (no --trust-base) allows local developer workflow.
    let out_dev = prove(repo.path(), ProveOptions::default());
    assert_eq!(out_dev.exit_code, EXIT_PROVED);

    // 3. Editing `pdd.json` `verify` fails closed under `--trust-base`.
    write_file(repo.path(), "pdd.json", r#"{"verify":{"test":"true"}}"#);
    let out_cfg = prove(
        repo.path(),
        ProveOptions {
            trust_base: true,
            ..Default::default()
        },
    );
    assert_eq!(out_cfg.exit_code, EXIT_NOT_PROVED);
    assert!(out_cfg.receipt.unwrap()["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r
            .as_str()
            .unwrap_or("")
            .contains("[trust-base-verify-config]")));
}

#[test]
fn require_clean_fails_closed_on_dirty_tree_and_passes_on_clean_commit() {
    let repo = make_repo(&[
        ("pdd.json", r#"{"verify":{"test":"true"}}"#),
        ("src/app.txt", "v1\n"),
    ]);
    git(repo.path(), &["checkout", "-q", "-b", "feat"]);
    write_file(repo.path(), "src/app.txt", "v2\n");

    let out_dirty = prove(
        repo.path(),
        ProveOptions {
            require_clean: true,
            ..Default::default()
        },
    );
    assert_eq!(out_dirty.exit_code, EXIT_NOT_PROVED);
    let rec = out_dirty.receipt.unwrap();
    assert_eq!(rec["dirty"], json!(true));
    assert_eq!(rec["proofScope"], json!("working-tree"));

    git(repo.path(), &["add", "-A"]);
    git(repo.path(), &["commit", "-q", "-m", "commit"]);
    let out_clean = prove(
        repo.path(),
        ProveOptions {
            require_clean: true,
            ..Default::default()
        },
    );
    assert_eq!(out_clean.exit_code, EXIT_PROVED);
    let rec_c = out_clean.receipt.unwrap();
    assert_eq!(rec_c["dirty"], json!(false));
    assert_eq!(rec_c["proofScope"], json!("commit"));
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
    assert_eq!(rec["overlayPaths"], json!([]));
    assert_eq!(rec["reason"], json!("proved"));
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
