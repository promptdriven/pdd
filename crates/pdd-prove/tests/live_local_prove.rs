//! Integration tests for `pdd prove` live-local stage, merge-base trust, and outcome precedence.

use pdd_core::live_local::{build_live_report, parse_live_local_declarations, EvidenceItem};
use pdd_prove::{
    run_prove_with_options, LiveLocalProveHook, LiveLocalProveOutcome, ProveOptions, ProveRequest,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

fn git(root: &Path, args: &[&str]) {
    assert!(
        Command::new("git")
            .current_dir(root)
            .args(args)
            .status()
            .unwrap()
            .success(),
        "git {args:?} failed"
    );
}

fn setup_two_commit_repo(root: &Path, base_pdd_json: &str, head_pdd_json: Option<&str>) {
    fs::create_dir_all(root).unwrap();
    git(root, &["init", "-q"]);
    git(root, &["config", "user.name", "Prove Test"]);
    git(root, &["config", "user.email", "prove@example.com"]);
    fs::write(root.join("pdd.json"), base_pdd_json).unwrap();
    fs::write(root.join("app.sh"), "echo v1\n").unwrap();
    git(root, &["add", "."]);
    git(root, &["commit", "-qm", "base"]);

    if let Some(next_json) = head_pdd_json {
        fs::write(root.join("pdd.json"), next_json).unwrap();
    }
    fs::write(root.join("app.sh"), "echo v2\n").unwrap();
    git(root, &["add", "."]);
    git(root, &["commit", "-qm", "change"]);
}

#[test]
fn prove_withholds_untrusted_live_local_edits_under_merge_base_trust() {
    let dir = tempdir().unwrap();
    let base_json = r#"{
  "verify": {"checks": [{"id": "smoke", "when": ["app.sh"], "run": "test -f app.sh"}]},
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app"],
  "proof_clauses": {"sync": {"parts": ["app"], "level": "Live-local", "needs": ["sh"]}}
}"#;
    let edited_json = r#"{
  "verify": {"checks": [{"id": "smoke", "when": ["app.sh"], "run": "test -f app.sh"}]},
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app"],
  "proof_clauses": {"sync": {"parts": ["app"], "level": "Simulated", "needs": []}}
}"#;
    setup_two_commit_repo(dir.path(), base_json, Some(edited_json));

    let env = BTreeMap::new();
    let req = ProveRequest {
        cwd: dir.path(),
        base: Some("HEAD^"),
        test: None,
        expect: None,
        overlay: None,
        setup: None,
        timeout_minutes: 1,
        json: true,
        env: &env,
    };
    let opts = ProveOptions {
        trust_base: true,
        focused: true,
        live_local_hook: Some(LiveLocalProveHook::new(|_, _, _| {
            panic!("hook must not run when merge-base trust blocks untrusted live_local edits")
        })),
        ..Default::default()
    };

    let out = run_prove_with_options(&req, &opts);
    assert_eq!(out.exit_code, 3);
    assert_eq!(out.outcome, "Not proved");
    let rec = out.receipt.unwrap();
    let reasons = rec["notProvedReasons"].as_array().unwrap();
    assert!(
        reasons
            .iter()
            .any(|r| r.as_str().unwrap_or("").contains("trust-base-live-local")),
        "{reasons:?}"
    );
    assert_eq!(rec["live_local"]["outcome"], "Not proved");
}

#[test]
fn prove_runs_live_local_hook_and_merges_coverage_and_exit_codes() {
    let dir = tempdir().unwrap();
    let pdd_json = r#"{
  "verify": {"checks": [{"id": "smoke", "when": ["app.sh"], "run": "test -f app.sh"}]},
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app", "worker"],
  "proof_clauses": {"sync": {"parts": ["app", "worker"], "level": "Live-local", "needs": ["sh"]}}
}"#;
    setup_two_commit_repo(dir.path(), pdd_json, None);

    let env = BTreeMap::new();
    let req = ProveRequest {
        cwd: dir.path(),
        base: Some("HEAD^"),
        test: None,
        expect: None,
        overlay: None,
        setup: None,
        timeout_minutes: 1,
        json: true,
        env: &env,
    };

    // 1. Passing live-local hook -> Proved (exit 0) with live_local coverage attached.
    let pass_json = pdd_json.to_string();
    let opts_pass = ProveOptions {
        trust_base: true,
        focused: true,
        live_local_hook: Some(LiveLocalProveHook::new(move |_, _, _| {
            let decl = parse_live_local_declarations(&pass_json);
            let (report, exit_code) = build_live_report(
                &decl,
                &[],
                &[
                    EvidenceItem::passed("sync", "app"),
                    EvidenceItem::passed("sync", "worker"),
                ],
                &BTreeSet::new(),
                true,
            );
            LiveLocalProveOutcome { exit_code, report }
        })),
        ..Default::default()
    };
    let out_pass = run_prove_with_options(&req, &opts_pass);
    assert_eq!(out_pass.exit_code, 0, "{:?}", out_pass.receipt);
    let rec = out_pass.receipt.unwrap();
    assert_eq!(rec["outcome"], "Proved");
    assert_eq!(rec["live_local"]["outcome"], "Proved");
    assert_eq!(
        rec["live_local"]["coverage"]["sync"]["status"],
        "Live-local"
    );

    // 2. Partial live-local hook -> Not proved (exit 3).
    let partial_json = pdd_json.to_string();
    let opts_partial = ProveOptions {
        trust_base: true,
        focused: true,
        live_local_hook: Some(LiveLocalProveHook::new(move |_, _, _| {
            let decl = parse_live_local_declarations(&partial_json);
            let (report, exit_code) = build_live_report(
                &decl,
                &[],
                &[EvidenceItem::passed("sync", "app")],
                &BTreeSet::new(),
                true,
            );
            LiveLocalProveOutcome { exit_code, report }
        })),
        ..Default::default()
    };
    let out_partial = run_prove_with_options(&req, &opts_partial);
    assert_eq!(out_partial.exit_code, 3);
    assert_eq!(out_partial.outcome, "Not proved");
    let rec_p = out_partial.receipt.unwrap();
    assert_eq!(
        rec_p["live_local"]["coverage"]["sync"]["parts"]["worker"],
        "Not proved"
    );

    // 3. `mock: true` skips live_local_hook completely and reports honest Not proved (exit 3).
    let opts_mock = ProveOptions {
        trust_base: true,
        focused: true,
        mock: true,
        live_local_hook: Some(LiveLocalProveHook::new(|_, _, _| {
            panic!("live_local_hook must not run when ProveOptions::mock is true")
        })),
        ..Default::default()
    };
    let out_mock = run_prove_with_options(&req, &opts_mock);
    assert_eq!(out_mock.exit_code, 3);
    assert_eq!(out_mock.outcome, "Not proved");
    let rec_m = out_mock.receipt.unwrap();
    assert_eq!(rec_m["live_local"]["outcome"], "Not proved");
    assert_eq!(
        rec_m["live_local"]["reasons"]["sync"],
        "Skipped local proof (--mock)."
    );
    assert!(rec_m["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r.as_str().unwrap_or("").contains("[mock-mode]")));
}

#[test]
fn prove_explicit_local_proof_without_clauses_exits_3_and_invalid_decl_under_mock_exits_2() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    git(root, &["config", "user.name", "Tester"]);
    git(root, &["config", "user.email", "tester@example.com"]);

    fs::write(
        root.join("pdd.json"),
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "verify": {"checks": [{"id": "unit", "when": ["**"], "run": "true"}]}
}"#,
    )
    .unwrap();
    fs::write(root.join("app.txt"), "v1\n").unwrap();
    git(root, &["add", "."]);
    git(root, &["commit", "-qm", "base"]);

    fs::write(root.join("app.txt"), "v2\n").unwrap();
    let env = BTreeMap::new();
    let req = ProveRequest {
        cwd: root,
        base: Some("main"),
        test: None,
        expect: None,
        overlay: None,
        setup: None,
        timeout_minutes: 5,
        json: true,
        env: &env,
    };

    // 1. Plain prove with `needs` and zero `Live-local` clauses -> ordinary Proved (exit 0).
    let out_plain = run_prove_with_options(
        &req,
        &ProveOptions {
            trust_base: true,
            focused: true,
            ..Default::default()
        },
    );
    assert_eq!(out_plain.exit_code, 0, "{:?}", out_plain.receipt);

    // 2. Explicit local-proof intent with zero `Live-local` clauses -> invokes hook -> exit 3 (Not proved).
    let out_explicit = run_prove_with_options(
        &req,
        &ProveOptions {
            trust_base: true,
            focused: true,
            explicit_local_proof: true,
            live_local_hook: Some(LiveLocalProveHook::new(|_, _, _| {
                let empty = parse_live_local_declarations("{}");
                let (report, exit_code) =
                    build_live_report(&empty, &[], &[], &BTreeSet::new(), true);
                LiveLocalProveOutcome { exit_code, report }
            })),
            ..Default::default()
        },
    );
    assert_eq!(out_explicit.exit_code, 3, "{:?}", out_explicit.receipt);
    assert_eq!(out_explicit.outcome, "Not proved");

    // 3. Invalid live declarations in syntactically valid JSON exit 2 EVEN under `mock: true`!
    fs::write(
        root.join("pdd.json"),
        r#"{
  "needs": {"pg": {"kind": "spawn", "image": "postgres", "mounts": ["/tmp"]}},
  "verify": {"timeout_minutes": 0}
}"#,
    )
    .unwrap();
    let out_bad_mock = run_prove_with_options(
        &req,
        &ProveOptions {
            trust_worktree: true,
            focused: true,
            mock: true,
            ..Default::default()
        },
    );
    assert_eq!(out_bad_mock.exit_code, 2, "{:?}", out_bad_mock.receipt);
}
