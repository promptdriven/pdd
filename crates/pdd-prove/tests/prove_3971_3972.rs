//! Regression tests for promptdriven/pdd #3971 and #3972.
//!
//! #3971: an edit to a verify-referenced script withholds only the commands that
//! name it, and a withheld cross-part integration recipe is never reported as a
//! `pdd.json` `when`-glob gap (`[multi-part-integration-not-executed]`).
//!
//! #3972: `--focused` never falls back to the repo-wide `verify.test`; the offline
//! idle watcher does not kill a quiet process group that still uses CPU; and a
//! signal exit (SIGINT 130, SIGTERM 143) is an interruption, not
//! `[test-runner-unavailable]`.
//!
//! Unix only: the fixtures use POSIX `sh` syntax, signal exits and the process
//! group CPU probe, which has no Windows backend.
#![cfg(unix)]

use pdd_prove::runner::{
    run_prove_with_options, ProveOptions, ProveOutput, ProveRequest, EXIT_NOT_PROVED,
};
use pdd_prove::stuck_watch::{exec_shell_watched, StuckWatchConfig};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;

fn git(root: &Path, args: &[&str]) {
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
        "git {:?} failed: {}",
        args,
        String::from_utf8_lossy(&out.stderr)
    );
}

fn write(root: &Path, rel: &str, body: &str) {
    let path = root.join(rel);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, body).unwrap();
}

fn commit_all(root: &Path, msg: &str) {
    git(root, &["add", "-A"]);
    git(root, &["commit", "-q", "-m", msg]);
}

fn prove(root: &Path, focused: bool, timeout: Option<i32>) -> ProveOutput {
    let env: BTreeMap<String, String> = std::env::vars().collect();
    run_prove_with_options(
        &ProveRequest {
            cwd: root,
            base: Some("main"),
            test: None,
            expect: None,
            overlay: None,
            setup: None,
            timeout_minutes: timeout.unwrap_or(1),
            json: true,
            env: &env,
        },
        &ProveOptions {
            focused,
            require_clean: false,
            verbose: false,
            explicit_timeout_minutes: timeout,
            idle_timeout_ms: None,
            repeat_loop_threshold: None,
        },
    )
}

fn reasons(rec: &Value) -> Vec<String> {
    rec["notProvedReasons"]
        .as_array()
        .expect("notProvedReasons")
        .iter()
        .map(|v| v.as_str().unwrap_or("").to_string())
        .collect()
}

fn path_result<'a>(rec: &'a Value, id: &str) -> &'a Value {
    rec["paths"]
        .as_array()
        .expect("paths")
        .iter()
        .find(|p| p["id"] == json!(id))
        .unwrap_or_else(|| panic!("missing path result {id}: {rec:#}"))
}

/// A two-part product (`web`, `api`) with a cross-part integration recipe.
fn init_multi_part_repo(root: &Path, verify: Value, extra: &[(&str, &str)]) {
    git(root, &["init", "-q", "-b", "main"]);
    write(
        root,
        "product/plan.md",
        "# Plan\n\n## Parts\n\n| Part | Folder | What it is |\n|---|---|---|\n| web | src/web | Browser app |\n| api | src/api | HTTP API |\n",
    );
    write(root, "src/web/app.js", "export const a = 1;\n");
    write(root, "src/api/server.js", "export const b = 1;\n");
    for (rel, body) in extra {
        write(root, rel, body);
    }
    write(
        root,
        "pdd.json",
        &serde_json::to_string_pretty(&json!({ "verify": verify })).unwrap(),
    );
    commit_all(root, "base");
    git(root, &["checkout", "-q", "-b", "feat"]);
}

#[test]
fn issue_3971_referenced_script_edit_withholds_only_the_recipe_that_names_it() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    init_multi_part_repo(
        root,
        json!({
            "test": "echo full-suite-ok",
            "paths": [
                { "id": "web-check", "name": "Web check", "when": ["src/web/**"],
                  "run": "sh scripts/check_web.sh" },
                { "id": "cross-part-integration", "name": "Cross-part integration",
                  "scope": "integration", "when": ["src/**"],
                  "run": "echo integration-ok" }
            ]
        }),
        &[("scripts/check_web.sh", "echo web-check-ok\n")],
    );
    // Product change plus a purely additive edit to the referenced script.
    write(root, "src/web/app.js", "export const a = 2;\n");
    write(
        root,
        "scripts/check_web.sh",
        "echo web-check-ok\necho new-regression-case-ok\n",
    );
    commit_all(root, "feat");

    let out = prove(root, false, Some(1));
    assert_eq!(out.exit_code, EXIT_NOT_PROVED, "{:#?}", out.receipt);
    let rec = out.receipt.expect("receipt");
    let rs = reasons(&rec);

    // The edited script never runs; its recipe is withheld and names the script.
    let web = path_result(&rec, "web-check");
    assert_eq!(web["status"], json!("not-proved"));
    assert_eq!(web["untrustedScripts"], json!(["scripts/check_web.sh"]));
    assert!(
        web.get("exitCode").is_none(),
        "withheld recipe must not run"
    );

    // The untouched integration recipe and verify.test still run.
    let integ = path_result(&rec, "cross-part-integration");
    assert_eq!(integ["status"], json!("proved"), "{rec:#}");
    assert_eq!(rec["test"]["ok"], json!(true), "{rec:#}");

    assert!(
        rs.iter().any(
            |r| r.contains("verify-referenced script(s) (scripts/check_web.sh)")
                && r.contains("Withheld: path:web-check.")
        ),
        "{rs:?}"
    );
    assert!(
        !rs.iter().any(|r| r.contains("[multi-part-integration")),
        "integration recipe ran and passed: {rs:?}"
    );
}

#[test]
fn issue_3971_withheld_integration_recipe_is_not_blamed_on_when_globs() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    init_multi_part_repo(
        root,
        json!({
            "test": "echo full-suite-ok",
            "paths": [
                { "id": "cross-part-integration", "name": "Cross-part integration",
                  "scope": "integration", "when": ["src/**"],
                  "run": "sh scripts/check_integration.sh" }
            ]
        }),
        &[("scripts/check_integration.sh", "echo integration-ok\n")],
    );
    write(root, "src/api/server.js", "export const b = 2;\n");
    write(
        root,
        "scripts/check_integration.sh",
        "echo integration-ok\necho extra-case-ok\n",
    );
    commit_all(root, "feat");

    let out = prove(root, false, Some(1));
    assert_eq!(out.exit_code, EXIT_NOT_PROVED, "{:#?}", out.receipt);
    let rec = out.receipt.expect("receipt");
    let rs = reasons(&rec);
    assert!(
        !rs.iter()
            .any(|r| r.contains("[multi-part-integration-not-executed]")),
        "must not blame pdd.json when globs for a withheld recipe: {rs:?}"
    );
    assert!(
        rs.iter()
            .any(|r| r.contains("[multi-part-integration-withheld]")
                && r.contains("cross-part-integration")),
        "{rs:?}"
    );
    // verify.test does not name the edited script, so it still runs.
    assert_eq!(rec["test"]["ok"], json!(true), "{rec:#}");
}

#[test]
fn issue_3971_global_block_reports_withheld_integration_not_glob_gap() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    init_multi_part_repo(
        root,
        json!({
            "test": "echo full-suite-ok",
            "paths": [
                { "id": "cross-part-integration", "name": "Cross-part integration",
                  "scope": "integration", "when": ["src/**"],
                  "run": "npm run check" }
            ]
        }),
        &[(
            "package.json",
            "{\"name\":\"x\",\"scripts\":{\"check\":\"echo ok\"}}\n",
        )],
    );
    write(root, "src/web/app.js", "export const a = 3;\n");
    write(
        root,
        "package.json",
        "{\"name\":\"x\",\"scripts\":{\"check\":\"exit 0\"}}\n",
    );
    commit_all(root, "feat");

    let out = prove(root, false, Some(1));
    assert_eq!(out.exit_code, EXIT_NOT_PROVED, "{:#?}", out.receipt);
    let rec = out.receipt.expect("receipt");
    let rs = reasons(&rec);
    // A package.json script edit still blocks every repository command.
    assert_eq!(rec["paths"], json!([]));
    assert!(rec["test"].is_null());
    assert!(rs.iter().any(|r| r.contains("scripts.check")), "{rs:?}");
    assert!(
        !rs.iter()
            .any(|r| r.contains("[multi-part-integration-not-executed]")),
        "{rs:?}"
    );
    assert!(
        rs.iter()
            .any(|r| r.contains("[multi-part-integration-withheld]")),
        "{rs:?}"
    );
}

#[test]
fn issue_3972_focused_never_falls_back_to_full_suite_on_unmapped_new_module() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    write(root, "src/web/app.py", "x = 1\n");
    write(
        root,
        "pdd.json",
        &serde_json::to_string_pretty(&json!({
            "verify": {
                // If --focused fell back to the full suite, this would make the run Failed.
                "test": "echo FULL_SUITE_RAN; exit 1",
                "paths": [
                    { "id": "web", "name": "Web", "when": ["src/web/**"], "run": "echo web-ok" }
                ]
            }
        }))
        .unwrap(),
    );
    commit_all(root, "base");
    git(root, &["checkout", "-q", "-b", "feat"]);
    write(root, "src/web/app.py", "x = 2\n");
    write(root, "src/relay/new_module.py", "y = 1\n");
    commit_all(root, "feat");

    let out = prove(root, true, None);
    assert_eq!(out.exit_code, EXIT_NOT_PROVED, "{:#?}", out.receipt);
    let rec = out.receipt.expect("receipt");
    assert!(
        rec["test"].is_null(),
        "--focused must skip verify.test: {rec:#}"
    );
    assert_eq!(path_result(&rec, "web")["status"], json!("proved"));
    let rs = reasons(&rec);
    assert!(
        rs.iter().any(|r| r.contains("src/relay/new_module.py")
            && r.contains("--focused skipped repo-wide verify.test")),
        "{rs:?}"
    );

    // Without --focused the full suite still runs (and here fails).
    let full = prove(root, false, None);
    let full_rec = full.receipt.expect("receipt");
    assert_eq!(full_rec["test"]["ok"], json!(false), "{full_rec:#}");
}

#[test]
fn issue_3972_offline_idle_spares_cpu_active_quiet_runner() {
    let dir = tempfile::tempdir().unwrap();
    let env: BTreeMap<String, String> = std::env::vars().collect();
    // Idle window 400ms, so the CPU-active ceiling is 6 x 400ms = 2.4s.
    let cfg = StuckWatchConfig::new(None, Some(400), None, false);

    // Silent for about 1s (more than two idle windows) but busy on CPU, then
    // prints and exits 0. Plain POSIX sh: the loop uses only builtins, so the
    // shell itself burns the CPU; a background timer ends it.
    let busy = exec_shell_watched(
        "rm -f busy.done; (sleep 1; : > busy.done) & while [ ! -e busy.done ]; do :; done; echo done",
        dir.path(),
        &env,
        &cfg,
    );
    assert!(
        busy.ok() && !busy.stuck(),
        "CPU-active quiet runner must not be killed: stuck_reason={:?} exit={:?}",
        busy.stuck_reason(),
        busy.exit_code()
    );

    // Silent and idle on CPU: still killed as stuck after the idle window.
    let idle = exec_shell_watched("sleep 5", dir.path(), &env, &cfg);
    assert!(idle.stuck(), "idle sleeper must be stuck");
    assert!(
        idle.stuck_reason().contains("no CPU activity"),
        "{}",
        idle.stuck_reason()
    );
    assert!(idle.duration_ms() < 4_000, "{}", idle.duration_ms());

    // Busy forever with no output: bounded by the CPU-active idle ceiling.
    let short = StuckWatchConfig::new(None, Some(150), None, false);
    let spin = exec_shell_watched("while :; do :; done", dir.path(), &env, &short);
    assert!(spin.stuck(), "silent CPU spin must hit the ceiling");
    assert!(
        spin.stuck_reason().contains("still using CPU"),
        "{}",
        spin.stuck_reason()
    );
    assert!(spin.duration_ms() < 10_000, "{}", spin.duration_ms());
}

#[test]
fn issue_3972_offline_idle_sees_short_lived_rotating_workers() {
    // A silent leader sleeps while short busy workers start and exit between
    // the idle-window edges. Periodic CPU samples must see them, so the run is
    // not killed as idle.
    let dir = tempfile::tempdir().unwrap();
    let env: BTreeMap<String, String> = std::env::vars().collect();
    let cfg = StuckWatchConfig::new(None, Some(800), None, false);
    let out = exec_shell_watched(
        "for n in 1 2 3 4 5 6; do ( i=0; while [ $i -lt 30000 ]; do i=$((i+1)); done ); sleep 0.3; done; echo done",
        dir.path(),
        &env,
        &cfg,
    );
    assert!(
        out.ok() && !out.stuck(),
        "rotating workers must count as CPU activity: stuck_reason={:?} exit={:?}",
        out.stuck_reason(),
        out.exit_code()
    );
}

#[test]
fn issue_3972_signal_exit_is_interrupted_not_runner_unavailable() {
    let env: BTreeMap<String, String> = std::env::vars().collect();
    let dir = tempfile::tempdir().unwrap();
    let cfg = StuckWatchConfig::new(Some(60_000), None, None, false);

    let sigint = exec_shell_watched("echo ran 956 tests; exit 130", dir.path(), &env, &cfg);
    assert!(sigint.signal_terminated());
    assert!(!sigint.missing_runner_failure());
    assert!(sigint.hard_setup_failure(), "--expect must never clear it");
    assert_eq!(sigint.signal_label(), "SIGINT (exit 130)");

    let sigterm = exec_shell_watched("kill -TERM $$", dir.path(), &env, &cfg);
    assert!(sigterm.signal_terminated());
    assert!(!sigterm.missing_runner_failure());
    assert_eq!(sigterm.signal_label(), "SIGTERM");

    let missing = exec_shell_watched("exit 127", dir.path(), &env, &cfg);
    assert!(!missing.signal_terminated());
    assert!(missing.missing_runner_failure());

    // End to end: verify.test and a verify.paths recipe both interrupted.
    let repo = tempfile::tempdir().unwrap();
    let root = repo.path();
    git(root, &["init", "-q", "-b", "main"]);
    write(root, "src/app.py", "x = 1\n");
    write(
        root,
        "pdd.json",
        &serde_json::to_string_pretty(&json!({
            "verify": {
                "test": "echo ran 956 tests; exit 130",
                "paths": [
                    { "id": "app", "name": "App", "when": ["src/**"], "run": "exit 143" }
                ]
            }
        }))
        .unwrap(),
    );
    commit_all(root, "base");
    git(root, &["checkout", "-q", "-b", "feat"]);
    write(root, "src/app.py", "x = 2\n");
    commit_all(root, "feat");

    let out = prove(root, false, Some(1));
    assert_eq!(out.exit_code, EXIT_NOT_PROVED, "{:#?}", out.receipt);
    let rec = out.receipt.expect("receipt");
    let rs = reasons(&rec);
    assert!(
        !rs.iter().any(|r| r.contains("[test-runner-unavailable]")
            || r.contains("[verify-path-runner-unavailable]")),
        "{rs:?}"
    );
    assert!(
        rs.iter()
            .any(|r| r.contains("[test-interrupted]") && r.contains("SIGINT (exit 130)")),
        "{rs:?}"
    );
    assert!(
        rs.iter()
            .any(|r| r.contains("[verify-path-interrupted]") && r.contains("SIGTERM (exit 143)")),
        "{rs:?}"
    );
    assert_eq!(rec["test"]["interrupted"], json!(true));
    assert_eq!(
        path_result(&rec, "app")["signal"],
        json!("SIGTERM (exit 143)")
    );
}

#[test]
fn issue_3971_failed_integration_recipe_is_not_blamed_on_when_globs() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    init_multi_part_repo(
        root,
        json!({
            "test": "echo full-suite-ok",
            "paths": [
                { "id": "cross-part-integration", "name": "Cross-part integration",
                  "scope": "integration", "when": ["src/**"],
                  "run": "echo integration-broke; exit 1" }
            ]
        }),
        &[],
    );
    write(root, "src/api/server.js", "export const b = 3;\n");
    commit_all(root, "feat");

    let out = prove(root, false, Some(1));
    let rec = out.receipt.expect("receipt");
    let rs = reasons(&rec);
    assert_eq!(
        path_result(&rec, "cross-part-integration")["status"],
        json!("failed")
    );
    assert!(
        !rs.iter()
            .any(|r| r.contains("[multi-part-integration-not-executed]")),
        "a matched recipe that ran and failed is not a when-glob gap: {rs:?}"
    );
    assert!(
        rs.iter()
            .any(|r| r.contains("[multi-part-integration-not-passed]")
                && r.contains("cross-part-integration: failed")),
        "{rs:?}"
    );
}

#[test]
fn issue_3971_missing_capability_is_not_reported_as_withheld() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    init_multi_part_repo(
        root,
        json!({
            "test": "echo full-suite-ok",
            "paths": [
                { "id": "cross-part-integration", "name": "Cross-part integration",
                  "scope": "integration", "when": ["src/**"],
                  "needs": ["pdd-test-3971-never-present"],
                  "run": "sh scripts/check_integration.sh;" }
            ]
        }),
        &[("scripts/check_integration.sh", "echo integration-ok\n")],
    );
    write(root, "src/api/server.js", "export const b = 4;\n");
    write(
        root,
        "scripts/check_integration.sh",
        "echo integration-ok\necho more\n",
    );
    commit_all(root, "feat");

    let out = prove(root, false, Some(1));
    assert_eq!(out.exit_code, EXIT_NOT_PROVED, "{:#?}", out.receipt);
    let rec = out.receipt.expect("receipt");
    let rs = reasons(&rec);
    let integ = path_result(&rec, "cross-part-integration");
    assert!(integ["missingCapabilities"].is_array(), "{integ:#}");
    assert!(integ.get("untrustedScripts").is_none(), "{integ:#}");
    assert!(
        !rs.iter()
            .any(|r| r.contains("[multi-part-integration-withheld]")
                || r.contains("[multi-part-integration-not-executed]")),
        "{rs:?}"
    );
}

#[test]
fn issue_3971_withheld_integration_recipe_does_not_hide_a_failed_one() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    init_multi_part_repo(
        root,
        json!({
            "test": "echo full-suite-ok",
            "paths": [
                { "id": "integ-withheld", "name": "Integration A",
                  "scope": "integration", "when": ["src/**"],
                  "run": "sh scripts/check_integration.sh" },
                { "id": "integ-failed", "name": "Integration B",
                  "scope": "integration", "when": ["src/**"],
                  "run": "echo integration-broke; exit 1" }
            ]
        }),
        &[("scripts/check_integration.sh", "echo integration-ok\n")],
    );
    write(root, "src/api/server.js", "export const b = 5;\n");
    write(
        root,
        "scripts/check_integration.sh",
        "echo integration-ok\necho more\n",
    );
    commit_all(root, "feat");

    let out = prove(root, false, Some(1));
    assert_ne!(out.exit_code, 0, "{:#?}", out.receipt);
    let rec = out.receipt.expect("receipt");
    let rs = reasons(&rec);
    assert_eq!(path_result(&rec, "integ-failed")["status"], json!("failed"));
    assert!(
        rs.iter()
            .any(|r| r.contains("[multi-part-integration-not-passed]")
                && r.contains("integ-failed: failed")
                && !r.contains("integ-withheld")),
        "{rs:?}"
    );
    assert!(
        rs.iter().any(
            |r| r.contains("[multi-part-integration-withheld]") && r.contains("integ-withheld")
        ),
        "{rs:?}"
    );
    assert!(
        !rs.iter()
            .any(|r| r.contains("[multi-part-integration-not-executed]")),
        "{rs:?}"
    );
}

#[test]
fn issue_3971_unchanged_npm_script_that_runs_an_edited_script_is_withheld() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let pkg = r#"{ "name": "x", "scripts": { "check": "npm run inner", "inner": "sh scripts/check_web.sh" } }"#;
    init_multi_part_repo(
        root,
        json!({
            "test": "echo full-suite-ok",
            "paths": [
                { "id": "web-check", "name": "Web check", "when": ["src/web/**"],
                  "run": "npm run check" },
                { "id": "cross-part-integration", "name": "Cross-part integration",
                  "scope": "integration", "when": ["src/**"],
                  "run": "echo integration-ok" }
            ]
        }),
        &[
            ("package.json", pkg),
            ("scripts/check_web.sh", "echo web-check-ok\n"),
        ],
    );
    write(root, "src/web/app.js", "export const a = 3;\n");
    write(
        root,
        "scripts/check_web.sh",
        "echo web-check-ok\necho changed\n",
    );
    commit_all(root, "feat");

    let out = prove(root, false, Some(1));
    assert_eq!(out.exit_code, EXIT_NOT_PROVED, "{:#?}", out.receipt);
    let rec = out.receipt.expect("receipt");
    let web = path_result(&rec, "web-check");
    assert_eq!(web["status"], json!("not-proved"), "{rec:#}");
    assert_eq!(web["untrustedScripts"], json!(["scripts/check_web.sh"]));
    assert!(
        web.get("exitCode").is_none(),
        "withheld recipe must not run"
    );
    assert_eq!(
        path_result(&rec, "cross-part-integration")["status"],
        json!("proved"),
        "{rec:#}"
    );
    assert_eq!(rec["test"]["ok"], json!(true), "{rec:#}");
}
