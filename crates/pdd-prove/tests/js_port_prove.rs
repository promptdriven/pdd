//! Rust ports of the user-visible `pdd prove` and formal-verification behavior that the
//! JS suites `test/core/prove.test.mjs`, `test/core/formal-verify.test.mjs` and the prove
//! parts of `test/redteam-hardening.test.mjs` guarded. Test commands use `sh` and `python3`
//! fakes so the tests need no Node, Go or pytest install.
#![allow(dead_code, unused_imports)]

use pdd_core::prompt_meta::extract_frontmatter_ports;
use pdd_core::verify_paths::{
    evaluate_perf_budget, extract_perf_metric, inspect_multi_part_integration_guard,
    is_production_surface_file, match_external_checks, match_perf_checks, match_verify_paths,
    parse_verify_config,
};
use pdd_prove::runner::{run_prove_with_options, ProveOptions, ProveRequest};
use pdd_prove::stuck_watch::summarize_test_output;
use pdd_prove::{
    build_runner_invocation, detect_repo_test_command, detect_repo_test_command_with_probe,
    discover_formal_scope, inspect_formal_file_binding, parse_pytest_verbose_report,
    parse_vitest_verbose_report, resolve_pytest_binary, run_formal_verification,
    verify_formal_mutation_control, FormalVerificationRequest,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::TempDir;

fn git(root: &Path, args: &[&str]) -> String {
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
        "git {args:?} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn put(root: &Path, rel: &str, content: &str) {
    let p = root.join(rel);
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(p, content).unwrap();
}

fn put_exec(root: &Path, rel: &str, content: &str) {
    put(root, rel, content);
    fs::set_permissions(root.join(rel), fs::Permissions::from_mode(0o755)).unwrap();
}

fn commit(root: &Path, msg: &str) {
    git(root, &["add", "-A"]);
    git(root, &["commit", "-q", "-m", msg]);
}

/// A git repo on `main` with `files` committed as the base commit.
fn repo_on(branch: &str, files: &[(&str, &str)]) -> (TempDir, PathBuf) {
    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    git(&root, &["init", "-q", "-b", branch]);
    for (rel, content) in files {
        put(&root, rel, content);
    }
    commit(&root, "base");
    (tmp, root)
}

fn repo(files: &[(&str, &str)]) -> (TempDir, PathBuf) {
    repo_on("main", files)
}

fn host_env(extra: &[(&str, &str)]) -> BTreeMap<String, String> {
    let mut env: BTreeMap<String, String> = std::env::vars().collect();
    env.remove("PDD_CAPABILITIES");
    for (k, v) in extra {
        env.insert((*k).to_string(), (*v).to_string());
    }
    env
}

/// A PATH that puts `dir` first.
fn path_with(dir: &Path) -> String {
    format!(
        "{}:{}",
        dir.display(),
        std::env::var("PATH").unwrap_or_default()
    )
}

#[derive(Default)]
struct Run<'a> {
    base: Option<&'a str>,
    test: Option<&'a str>,
    expect: Option<&'a str>,
    overlay: Option<&'a str>,
    setup: Option<&'a str>,
    env: Option<&'a BTreeMap<String, String>>,
    opts: ProveOptions,
}

fn prove(root: &Path, run: Run<'_>) -> (i32, Value) {
    let default_env = host_env(&[]);
    let out = run_prove_with_options(
        &ProveRequest {
            cwd: root,
            base: run.base,
            test: run.test,
            expect: run.expect,
            overlay: run.overlay,
            setup: run.setup,
            timeout_minutes: 2,
            json: true,
            env: run.env.unwrap_or(&default_env),
        },
        &run.opts,
    );
    (out.exit_code, out.receipt.unwrap_or(Value::Null))
}

fn reasons(receipt: &Value) -> Vec<String> {
    receipt["notProvedReasons"]
        .as_array()
        .map(|a| {
            a.iter()
                .map(|v| v.as_str().unwrap_or("").to_string())
                .collect()
        })
        .unwrap_or_default()
}

fn has_reason(receipt: &Value, needle: &str) -> bool {
    reasons(receipt).iter().any(|r| r.contains(needle))
}

fn strings(v: &Value) -> Vec<String> {
    v.as_array()
        .map(|a| {
            a.iter()
                .map(|x| x.as_str().unwrap_or("").to_string())
                .collect()
        })
        .unwrap_or_default()
}

fn s(v: &[&str]) -> Vec<String> {
    v.iter().map(|x| (*x).to_string()).collect()
}

// prove.test.mjs: verify.external and verify.perf parsing, matching, metrics and budgets.
#[test]
fn verify_external_and_perf_schema_matching_metrics_and_budgets() {
    let cfg = parse_verify_config(
        Some(&json!({"verify": {
            "external": [
                {"id": "cli-smoke", "name": "CLI E2E", "kind": "cli", "run": "sh scripts/cli-smoke.sh", "timeout_ms": 15000},
                {"id": "web-e2e", "kind": "playwright", "when": ["ui/**"], "run": "npx playwright test", "needs": ["browser"]}
            ],
            "perf": [
                {"id": "snake-author", "when": ["skills/**", "src/**"], "run": "sh bench.sh", "metric": "json:timing.author_ms",
                 "max_regression_pct": 15, "max_absolute_ms": 2000, "min_delta_ms": 10, "samples": 3},
                {"id": "cli-wall", "run": "pdd --version"}
            ]
        }})),
        "pdd.json",
    );
    assert!(cfg.errors().is_empty(), "{:?}", cfg.errors());
    assert!(cfg.is_configured());
    let ext = cfg.external();
    assert_eq!(ext.len(), 2);
    assert_eq!(ext[0].kind(), "cli");
    assert_eq!(ext[0].timeout_ms(), Some(15000));
    assert_eq!(ext[1].needs(), &["browser"]);
    let perf = cfg.perf();
    assert_eq!(
        (
            perf[0].metric(),
            perf[0].max_regression_pct(),
            perf[0].max_absolute_ms()
        ),
        ("json:timing.author_ms", 15.0, Some(2000.0))
    );
    assert_eq!((perf[0].min_delta_ms(), perf[0].samples()), (10.0, 3));
    // Defaults for a bare perf check.
    assert_eq!(
        (perf[1].metric(), perf[1].max_regression_pct()),
        ("duration_ms", 20.0)
    );
    assert_eq!((perf[1].min_delta_ms(), perf[1].samples()), (50.0, 1));

    // An omitted `when` always matches; a scoped `when` filters.
    for (touched, want_ext, want_perf) in [
        (
            "src/a.mjs",
            vec!["cli-smoke"],
            vec!["snake-author", "cli-wall"],
        ),
        ("ui/app.tsx", vec!["cli-smoke", "web-e2e"], vec!["cli-wall"]),
        ("README.md", vec!["cli-smoke"], vec!["cli-wall"]),
    ] {
        let files = s(&[touched]);
        let got_ext: Vec<String> = match_external_checks(&cfg, &files)
            .iter()
            .map(|c| c.id().to_string())
            .collect();
        let got_perf: Vec<String> = match_perf_checks(&cfg, &files)
            .iter()
            .map(|c| c.id().to_string())
            .collect();
        assert_eq!(got_ext, s(&want_ext), "external for {touched}");
        assert_eq!(got_perf, s(&want_perf), "perf for {touched}");
    }

    // Invalid entries fail closed with one error each.
    let bad = parse_verify_config(
        Some(&json!({"verify": {
            "external": [
                {"id": "dup", "kind": "cli", "run": "sh a.sh"},
                {"id": "dup", "kind": "cli", "run": "sh b.sh"},
                {"id": "bad-kind", "kind": "ftp", "run": "sh a.sh"},
                {"id": "bad-when", "when": [null], "run": "sh a.sh"},
                {"id": "bad-needs", "needs": [null], "run": "sh a.sh"},
                {"id": "bad-timeout", "timeout_ms": 50, "run": "sh a.sh"}
            ],
            "perf": [
                {"id": "bad-metric", "run": "sh a.sh", "metric": "json:__proto__.x"},
                {"id": "bad-pct", "run": "sh a.sh", "max_regression_pct": 600},
                {"id": "bad-abs", "run": "sh a.sh", "max_absolute_ms": 0},
                {"id": "bad-samples", "run": "sh a.sh", "samples": 11},
                {"id": "bad-null-abs", "run": "sh a.sh", "max_absolute_ms": null}
            ]
        }})),
        "pdd.json",
    );
    assert!(bad.errors().len() >= 10, "{:?}", bad.errors());
    let json_default = parse_verify_config(
        Some(&json!({"verify": {"perf": [{"id": "j", "run": "sh a.sh", "metric": "json:bytes"}]}})),
        "pdd.json",
    );
    assert!(json_default.errors().is_empty());
    assert_eq!(json_default.perf()[0].min_delta_ms(), 0.0);

    // Metric extraction reads only the last JSON object line and refuses unsafe paths.
    let m = extract_perf_metric("duration_ms", Some(123.0), "");
    assert_eq!((m.ok(), m.value()), (true, Some(123.0)));
    assert!(!extract_perf_metric("duration_ms", Some(-1.0), "").ok());
    let nested = extract_perf_metric(
        "json:timing.author_ms",
        None,
        "warmup log\n{\"timing\":{\"author_ms\":141.5}}\n",
    );
    assert_eq!(nested.value(), Some(141.5));
    for (metric, stdout) in [
        ("json:timing.missing", "{\"timing\":{\"author_ms\":10}}"),
        ("json:toString", "{\"a\":1}"),
        ("json:__proto__.polluted", "{\"a\":1}"),
        ("json:a..b", "{\"a\":{\"b\":1}}"),
        ("json:items.0", "{\"items\":[10]}"),
        ("json:items.length", "{\"items\":[10]}"),
        ("json:ms", "{\"ms\":50}\n{\"ms\":-5}\n"),
    ] {
        assert!(
            !extract_perf_metric(metric, None, stdout).ok(),
            "{metric} must not extract"
        );
    }

    // Median-of-N budgets: noise floor, regression, absolute ceiling, and invalid input.
    let within = evaluate_perf_budget(
        &[100.0, 110.0, 120.0],
        &[115.0, 120.0, 130.0],
        20.0,
        None,
        5.0,
        "duration_ms",
    );
    assert!(within.passed());
    assert_eq!(
        (within.base_median(), within.head_median()),
        (Some(110.0), Some(120.0))
    );
    assert!(evaluate_perf_budget(
        &[10.0, 10.0],
        &[30.0, 30.0],
        20.0,
        None,
        50.0,
        "duration_ms"
    )
    .passed());
    let regress = evaluate_perf_budget(
        &[135.0, 139.0, 145.0],
        &[170.0, 177.5, 180.0],
        20.0,
        None,
        10.0,
        "duration_ms",
    );
    assert!(!regress.passed());
    assert_eq!(regress.reason(), "exceeded_regression_budget");
    assert!(
        regress.summary().contains("REGRESSION"),
        "{}",
        regress.summary()
    );
    let absolute = evaluate_perf_budget(
        &[1900.0],
        &[2050.0],
        20.0,
        Some(2000.0),
        10.0,
        "duration_ms",
    );
    assert_eq!(
        (absolute.passed(), absolute.reason()),
        (false, "exceeded_absolute_budget")
    );
    for (base, head, min_delta, want) in [
        (vec![0.0, 0.0], vec![0.0, 0.0], 5.0, true),
        (vec![0.0], vec![4.0], 5.0, true),
        (vec![0.0], vec![6.0], 5.0, false),
        (vec![], vec![100.0], 0.0, false),
        (vec![100.0], vec![f64::NAN], 0.0, false),
        (vec![-1.0], vec![10.0], 0.0, false),
    ] {
        assert_eq!(
            evaluate_perf_budget(&base, &head, 20.0, None, min_delta, "duration_ms").passed(),
            want,
            "base={base:?} head={head:?}"
        );
    }
    for (pct, abs, min_delta) in [
        (f64::NAN, None, 0.0),
        (20.0, None, f64::NAN),
        (20.0, Some(f64::NAN), 0.0),
    ] {
        let r = evaluate_perf_budget(&[100.0], &[500.0], pct, abs, min_delta, "duration_ms");
        assert_eq!(r.reason(), "invalid_budget");
    }
}

// prove.test.mjs: CODEOWNERS exemption, Astra #8 / R2 #6 surface table, schema errors.
#[test]
fn surface_classification_codeowners_and_verify_schema_errors() {
    for (path, surface) in [
        ("CODEOWNERS", false),
        (".github/CODEOWNERS", false),
        ("docs/CODEOWNERS", false),
        (".github/codeowners", false),
        (".github/workflows/CODEOWNERS", false),
        ("src/CODEOWNERS", true),
        ("sub/.github/CODEOWNERS", true),
        ("CODEOWNERS.bak", true),
        (".github/workflows/ci.yml", false),
        (".github/actions/setup/action.yml", false),
        (".github/scripts/helper.py", false),
        (".github/dependabot.yml", false),
        (".github/ISSUE_TEMPLATE/bug.md", false),
        (".github/PULL_REQUEST_TEMPLATE.md", false),
        ("ui/checkout.ui.svg", true),
        ("requirements.txt", true),
        ("CMakeLists.txt", true),
        ("src/docs/route.ts", true),
        ("pkg/__pycache__/mod.cpython-314.pyc", false),
        (".pytest_cache/v/cache/lastfailed", false),
        ("node_modules/pkg/index.js", false),
        (".DS_Store", false),
        ("docs/guide.md", false),
        ("README.md", false),
        ("LICENSE", false),
        (".gitignore", false),
        ("services/api/.gitignore", false),
        ("pdd.json", false),
    ] {
        assert_eq!(is_production_surface_file(path), surface, "{path}");
    }

    let cfg = parse_verify_config(
        Some(&json!({"verify": {"paths": [{"id": "src", "when": ["src/**"], "run": "true"}]}})),
        "pdd.json",
    );
    let owners = match_verify_paths(
        &cfg,
        &s(&[".github/CODEOWNERS", "CODEOWNERS", "docs/CODEOWNERS"]),
    );
    assert!(owners.matched().is_empty() && owners.changed_surfaces().is_empty());
    assert!(owners.unmapped_surfaces().is_empty());
    let wf = match_verify_paths(
        &cfg,
        &s(&[
            ".github/workflows/ci.yml",
            ".github/scripts/helper.py",
            ".github/actions/setup/action.yml",
        ]),
    );
    assert!(wf.matched().is_empty() && wf.changed_surfaces().is_empty());
    assert!(wf.unmapped_surfaces().is_empty());
    let unmapped = match_verify_paths(&cfg, &s(&["lib/unmapped.py"]));
    assert_eq!(unmapped.unmapped_surfaces(), &["lib/unmapped.py"]);

    // Bad schema: blank test, duplicate id, catastrophic glob, unknown tier.
    let bad = parse_verify_config(
        Some(&json!({"verify": {
            "test": "   ",
            "paths": [
                {"id": "dup", "when": ["src/**"], "run": "true"},
                {"id": "dup", "when": ["src/**"], "run": "true"},
                {"id": "bad-glob", "when": ["*a*a*a*a*a*a*a*a*a*a*a*a*"], "run": "true"},
                {"id": "bad-tier", "tier": "magic", "when": ["src/**"], "run": "true"}
            ]
        }})),
        "pdd.json",
    );
    assert!(bad.errors().len() >= 4, "{:?}", bad.errors());
    assert!(bad
        .errors()
        .iter()
        .any(|e| e.contains("tier must be one of")));

    // End to end: CODEOWNERS and root .github/** edits are Proved; unmapped production files fail closed.
    let base = [
        (
            "pdd.json",
            r#"{"verify":{"test":"true","paths":[{"id":"app","when":["src/**"],"run":"true"}]}}"#,
        ),
        ("src/app.sh", "echo 42\n"),
    ];
    for (rel, want_exit) in [
        (".github/CODEOWNERS", 0),
        ("CODEOWNERS", 0),
        (".github/workflows/ci.yml", 0),
        (".github/scripts/helper.py", 0),
        (".github/actions/setup/action.yml", 0),
        (".github/dependabot.yml", 0),
        ("lib/unmapped.py", 3),
        ("sub/.github/CODEOWNERS", 3),
    ] {
        let (_t, root) = repo(&base);
        git(&root, &["checkout", "-q", "-b", "feat"]);
        put(&root, rel, "* @maintainers\n");
        commit(&root, "edit");
        let (code, receipt) = prove(&root, Run::default());
        assert_eq!(code, want_exit, "unexpected exit for {rel}");
        if want_exit == 0 {
            assert_eq!(receipt["changedSurfaces"], json!([]));
            assert_eq!(receipt["notProvedReasons"], json!([]));
        } else {
            assert_eq!(receipt["changedSurfaces"], json!([rel]));
            assert!(has_reason(&receipt, rel));
        }
    }
}

#[test]
fn focused_prove_excludes_github_automation_but_honors_explicit_verify_paths() {
    let focused = || Run {
        base: Some("main"),
        opts: ProveOptions {
            focused: true,
            ..ProveOptions::default()
        },
        ..Run::default()
    };

    // Case 1: .github/** + docs/prompts only -> changedSurfaces: [], Proved (exit 0), skips verify.test.
    {
        let (_t, root) = repo(&[
            (
                "pdd.json",
                r#"{"verify":{"test":"echo ran > .full-suite-ran","paths":[{"id":"src","when":["src/**"],"run":"echo src > .src-ran"}]}}"#,
            ),
            ("src/app.sh", "echo 1\n"),
        ]);
        git(&root, &["checkout", "-q", "-b", "feat-github-only"]);
        put(&root, ".github/workflows/ci.yml", "name: CI\n");
        put(&root, ".github/scripts/helper.py", "print('ok')\n");
        put(&root, ".github/actions/foo/action.yml", "name: Foo\n");
        put(&root, ".github/dependabot.yml", "version: 2\n");
        put(&root, ".github/ISSUE_TEMPLATE/bug.md", "# Bug\n");
        put(&root, "docs/ci.md", "# CI\n");
        commit(&root, "ci and docs");

        let (code, r) = prove(&root, focused());
        assert_eq!(code, 0);
        assert_eq!(r["outcome"], json!("Proved"));
        assert_eq!(r["changedSurfaces"], json!([]));
        assert_eq!(r["notProvedReasons"], json!([]));
        assert!(r["test"].is_null());
        assert!(!root.join(".full-suite-ran").exists());
        assert!(!root.join(".src-ran").exists());
    }

    // Case 2: Mapped production file + .github/** -> runs mapped recipe, does not fail on .github/**.
    {
        let (_t, root) = repo(&[
            (
                "pdd.json",
                r#"{"verify":{"test":"echo ran > .full-suite-ran","paths":[{"id":"src","when":["src/**"],"run":"echo src > .src-ran"}]}}"#,
            ),
            ("src/app.sh", "echo 1\n"),
        ]);
        git(&root, &["checkout", "-q", "-b", "feat-mapped-plus-ci"]);
        put(&root, "src/app.sh", "echo 2\n");
        put(&root, ".github/workflows/ci.yml", "name: CI\n");
        put(&root, ".github/scripts/check.sh", "echo check\n");
        commit(&root, "mapped plus ci");

        let (code, r) = prove(&root, focused());
        assert_eq!(code, 0);
        assert_eq!(r["outcome"], json!("Proved"));
        assert_eq!(r["changedSurfaces"], json!(["src/app.sh"]));
        assert_eq!(r["notProvedReasons"], json!([]));
        assert!(root.join(".src-ran").exists());
        assert!(!root.join(".full-suite-ran").exists());
    }

    // Case 3: Explicit verify.paths glob targeting .github/scripts/** STILL matches and executes.
    {
        let (_t, root) = repo(&[
            (
                "pdd.json",
                r#"{"verify":{"test":"echo ran > .full-suite-ran","paths":[{"id":"src","when":["src/**"],"run":"true"},{"id":"ci-scripts","when":[".github/scripts/**"],"run":"sh test/check_ci.sh"}]}}"#,
            ),
            ("src/app.sh", "echo 1\n"),
            ("test/check_ci.sh", "echo ok > .ci-recipe-ran\n"),
        ]);
        git(&root, &["checkout", "-q", "-b", "feat-explicit-ci"]);
        put(&root, ".github/scripts/helper.py", "print('v2')\n");
        commit(&root, "update ci helper");

        let (code, r) = prove(&root, focused());
        assert_eq!(code, 0);
        assert_eq!(r["outcome"], json!("Proved"));
        assert_eq!(r["changedSurfaces"], json!([]));
        assert!(root.join(".ci-recipe-ran").exists());
        assert!(!root.join(".full-suite-ran").exists());
        let matched_ids: Vec<&str> = r["paths"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|p| p["id"].as_str())
            .collect();
        assert_eq!(matched_ids, vec!["ci-scripts"]);
        assert_eq!(r["paths"][0]["status"], json!("proved"));
    }

    // Case 3b: Failing explicit verify.paths recipe on .github/scripts/** fails closed with exit 1.
    {
        let (_t, root) = repo(&[
            (
                "pdd.json",
                r#"{"verify":{"test":"true","paths":[{"id":"ci-scripts","when":[".github/scripts/**"],"run":"exit 1"}]}}"#,
            ),
            (".github/scripts/helper.py", "print('v1')\n"),
        ]);
        git(&root, &["checkout", "-q", "-b", "feat-explicit-ci-fail"]);
        put(&root, ".github/scripts/helper.py", "print('broken')\n");
        commit(&root, "break ci helper");

        let (code, r) = prove(&root, focused());
        assert_eq!(code, 1);
        assert_eq!(r["outcome"], json!("Failed"));
    }

    // Case 4: Genuine unmapped production file still fails closed with exit 3 even alongside .github/**.
    {
        let (_t, root) = repo(&[
            (
                "pdd.json",
                r#"{"verify":{"test":"echo ran > .full-suite-ran","paths":[{"id":"app","when":["app/**"],"run":"true"}]}}"#,
            ),
            ("app/main.py", "x = 1\n"),
        ]);
        git(&root, &["checkout", "-q", "-b", "feat-unmapped"]);
        put(&root, "src/unmapped.py", "y = 2\n");
        put(&root, ".github/workflows/ci.yml", "name: CI\n");
        commit(&root, "unmapped plus ci");

        let (code, r) = prove(&root, focused());
        assert_eq!(code, 3);
        assert_eq!(r["outcome"], json!("Not proved"));
        assert_eq!(r["changedSurfaces"], json!(["src/unmapped.py"]));
        assert!(has_reason(&r, "src/unmapped.py"));
        assert!(!has_reason(&r, ".github/workflows/ci.yml"));
        assert!(!root.join(".full-suite-ran").exists());
    }
}

// prove.test.mjs G1/G2 + Astra #1/#2 + R2 #1: zero-flag outcomes, capabilities, base trust.
#[test]
fn zero_flag_prove_capabilities_base_trust_and_fail_closed_bases() {
    let pdd_json = r#"{"verify":{"test":"sh test/unit.sh","paths":[
        {"id":"billing","name":"Billing recipe","when":["src/billing/**"],"run":"true"},
        {"id":"ui-browser","name":"Browser E2E","when":["src/ui/**"],"run":"true","needs":["browser","custom:display"]}]}}"#;
    let (_t, root) = repo(&[
        ("pdd.json", pdd_json),
        ("src/billing/calc.sh", "echo 5\n"),
        ("src/ui/view.sh", "echo ok\n"),
        ("src/other/worker.sh", "echo 1\n"),
        (
            "test/unit.sh",
            "[ \"$(sh src/billing/calc.sh)\" = 5 ] || { echo WANT_FIVE; exit 1; }\n",
        ),
    ]);
    git(&root, &["checkout", "-q", "-b", "feat"]);

    // Mapped change -> Proved with a pdd.prove.v1 receipt.
    put(&root, "src/billing/calc.sh", "echo $((2 + 3))\n");
    let (code, r) = prove(&root, Run::default());
    assert_eq!(code, 0, "{r}");
    assert_eq!(
        (
            &r["schema_version"],
            &r["mode"],
            &r["outcome"],
            &r["baseRef"]
        ),
        (
            &json!("pdd.prove.v1"),
            &json!("verify"),
            &json!("Proved"),
            &json!("main")
        )
    );
    assert_eq!(r["test"]["ok"], json!(true));
    assert_eq!(r["paths"][0]["status"], json!("proved"));

    // Missing capability -> Not proved with the missing list; given capabilities -> Proved.
    put(&root, "src/ui/view.sh", "echo v2\n");
    let no_caps = host_env(&[("PDD_CAPABILITIES", "!browser,!custom:display")]);
    let (code, r) = prove(
        &root,
        Run {
            env: Some(&no_caps),
            ..Run::default()
        },
    );
    assert_eq!(code, 3, "{r}");
    let ui = r["paths"]
        .as_array()
        .unwrap()
        .iter()
        .find(|p| p["id"] == "ui-browser")
        .unwrap();
    assert_eq!(ui["status"], json!("not-proved"));
    assert_eq!(
        ui["missingCapabilities"],
        json!(["browser", "custom:display"])
    );
    let caps = host_env(&[("PDD_CAPABILITIES", "browser,custom:display")]);
    let (code, r) = prove(
        &root,
        Run {
            env: Some(&caps),
            ..Run::default()
        },
    );
    assert_eq!(code, 0, "{r}");

    // Weakening pdd.json on the branch cannot drop merge-base needs.
    put(
        &root,
        "pdd.json",
        r#"{"verify":{"test":"true","paths":[{"id":"ui-browser","when":["src/ui/**"],"run":"true"}]}}"#,
    );
    let (code, r) = prove(
        &root,
        Run {
            env: Some(&no_caps),
            ..Run::default()
        },
    );
    assert_eq!(code, 3, "base needs must still apply: {r}");
    assert!(
        r["configSource"]
            .as_str()
            .unwrap_or("")
            .ends_with("pdd.json"),
        "{r}"
    );
    git(&root, &["checkout", "--", "pdd.json"]);

    // Failing suite -> Failed.
    put(&root, "src/billing/calc.sh", "echo 4\n");
    let (code, r) = prove(
        &root,
        Run {
            env: Some(&caps),
            ..Run::default()
        },
    );
    assert_eq!((code, &r["test"]["ok"]), (1, &json!(false)), "{r}");

    // Verify config that exists only on the branch or only in the working tree is not trusted.
    let branch_cfg =
        r#"{"verify":{"test":"true","paths":[{"id":"app","when":["src/**"],"run":"true"}]}}"#;
    let (_t2, b) = repo(&[("src/app.sh", "echo 1\n")]);
    git(&b, &["checkout", "-q", "-b", "add-verify"]);
    put(&b, "pdd.json", branch_cfg);
    put(&b, "src/app.sh", "echo 2\n");
    commit(&b, "branch verify");
    let (code, r) = prove(&b, Run::default());
    assert_eq!(code, 3, "{r}");
    assert!(has_reason(&r, "not yet trusted on merge base"), "{r}");
    let (_t3, m) = repo(&[("src/app.sh", "echo 1\n")]);
    put(&m, "pdd.json", branch_cfg);
    put(&m, "src/app.sh", "echo 2\n");
    let (code, r) = prove(&m, Run::default());
    assert_eq!(
        code, 3,
        "uncommitted pdd.json on main must not self-authorize: {r}"
    );
    assert!(has_reason(&r, "not yet trusted on merge base"), "{r}");

    // Unresolvable base, no default base branch, and an unrelated base all fail closed.
    let (code, _) = prove(
        &m,
        Run {
            base: Some("refs/heads/nonexistent-ref"),
            ..Run::default()
        },
    );
    assert_eq!(code, 3);
    let (_t4, custom) = repo_on(
        "custom-dev",
        &[("pdd.json", r#"{"verify":{"test":"true"}}"#)],
    );
    assert_eq!(prove(&custom, Run::default()).0, 3);
    let (_t5, orphan) = repo(&[("a.sh", "echo 1\n")]);
    git(&orphan, &["checkout", "-q", "--orphan", "unrelated-base"]);
    git(&orphan, &["rm", "-rf", "-q", "."]);
    put(&orphan, "pdd.json", "{}\n");
    commit(&orphan, "unrelated root");
    git(&orphan, &["checkout", "-q", "main"]);
    assert_eq!(
        prove(
            &orphan,
            Run {
                base: Some("unrelated-base"),
                ..Run::default()
            }
        )
        .0,
        3
    );
}

// prove.test.mjs G1 bug-contrast: colocated overlay, scrubbed env, isolated --setup, causal --expect.
#[test]
fn bug_contrast_overlay_isolation_and_causal_expect() {
    let (_t, root) = repo(&[("src/mathx.py", "def divide(a, b):\n    return a / b\n")]);
    git(&root, &["checkout", "-q", "-b", "fix-div-zero"]);
    put(
        &root,
        "src/mathx.py",
        "def divide(a, b):\n    if b == 0:\n        raise ValueError('ERR_DIVIDE_BY_ZERO')\n    return a / b\n",
    );
    commit(&root, "fix");
    // Uncommitted colocated test file must be overlaid into both worktrees.
    put(
        &root,
        "src/test_mathx.py",
        "import os, sys\nsys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))\nfrom mathx import divide\n\
for k in ('GH_TOKEN', 'OPENAI_API_KEY', 'CODEX_THREAD_ID'):\n    assert k not in os.environ, 'env ' + k + ' must be scrubbed'\n\
try:\n    divide(10, 0)\nexcept ValueError as e:\n    sys.exit(0 if 'ERR_DIVIDE_BY_ZERO' in str(e) else 1)\n\
except ZeroDivisionError:\n    print('expected ERR_DIVIDE_BY_ZERO')\n    sys.exit(1)\n",
    );
    let secrets = host_env(&[
        ("GH_TOKEN", "ghp_secret_must_be_scrubbed"),
        ("OPENAI_API_KEY", "sk-secret-must-be-scrubbed"),
        ("CODEX_THREAD_ID", "thread-secret"),
    ]);
    let test = "python3 src/test_mathx.py";
    let (code, r) = prove(
        &root,
        Run {
            base: Some("main"),
            test: Some(test),
            expect: Some("expected ERR_DIVIDE_BY_ZERO"),
            setup: Some("echo isolated > .setup-marker"),
            env: Some(&secrets),
            ..Run::default()
        },
    );
    assert_eq!(code, 0, "{r}");
    assert_eq!(r["reason"], json!("proved"));
    assert_eq!(r["overlayPaths"], json!(["src/test_mathx.py"]));
    assert_eq!(
        (
            &r["base"]["ok"],
            &r["base"]["expectedFound"],
            &r["head"]["ok"]
        ),
        (&json!(false), &json!(true), &json!(true))
    );
    assert!(
        !root.join(".setup-marker").exists(),
        "--setup must not touch the caller checkout"
    );

    // Missing module -> setup-error; wrong symptom -> wrong-reason; passing base -> base-passes.
    put(
        &root,
        "src/test_broken.py",
        "from nonexistent_dep_xyz import nope\nprint(nope)\n",
    );
    for (test, expect, want_code, want_reason) in [
        (
            "python3 src/test_broken.py",
            "ModuleNotFoundError",
            3,
            "setup-error",
        ),
        (test, "COMPLETELY_DIFFERENT_SYMPTOM", 3, "wrong-reason"),
        ("true", "ERR_DIVIDE_BY_ZERO", 1, "base-passes"),
    ] {
        let (code, r) = prove(
            &root,
            Run {
                base: Some("main"),
                test: Some(test),
                expect: Some(expect),
                ..Run::default()
            },
        );
        assert_eq!(
            (code, r["reason"].as_str().unwrap_or("")),
            (want_code, want_reason),
            "{test} / {expect}: {r}"
        );
    }
}

// prove.test.mjs Astra #3/#4/#5/#6 and R2 #3/#4/#5: worktree parity and fail-closed contrast.
#[test]
fn bug_contrast_mirrors_deletes_renames_modes_and_refuses_signals_and_symlinks() {
    // Deleting a failing test mirrors into base -> base passes -> Failed; head runs never touch
    // the caller checkout; a broad set of credential env vars is scrubbed.
    let scrubbed = [
        "GH_CUSTOM",
        "GITHUB_ACTOR",
        "CLAUDE_CODE_USE_BEDROCK",
        "ANTHROPIC_BASE_URL",
        "OPENAI_ORG_ID",
        "CODEX_HOME",
        "HERDR_SOCKET",
        "PDD_CUSTOM",
        "AWS_ACCESS_KEY_ID",
        "STRIPE_API_KEY",
        "DB_PASSWORD",
        "CUSTOM_SECRET",
        "AUTH_TOKEN",
        "CLAUDE_CONFIG_DIR",
        "SSH_AUTH_SOCK",
        "SSH_AGENT_PID",
        "GPG_AGENT_INFO",
        "NPM_TOKEN",
        "GEMINI_API_KEY",
        "GOOGLE_APPLICATION_CREDENTIALS",
        "ANTIGRAVITY_TOKEN",
    ];
    let checks: String = scrubbed
        .iter()
        .map(|k| format!("[ -z \"${k}\" ] || {{ echo LEAK:{k}; exit 2; }}\n"))
        .collect();
    let side = format!("echo isolated > side-effect-marker.tmp\n{checks}");
    let (_t, root) = repo(&[
        ("test/failing.sh", "echo DELIBERATE_FAIL; exit 1\n"),
        ("test/side_effect.sh", side.as_str()),
    ]);
    git(&root, &["checkout", "-q", "-b", "delete-failing-test"]);
    fs::remove_file(root.join("test/failing.sh")).unwrap();
    let extra: Vec<(&str, &str)> = scrubbed.iter().map(|k| (*k, "x")).collect();
    let leaky = host_env(&extra);
    let (code, r) = prove(
        &root,
        Run {
            base: Some("main"),
            test: Some("for f in test/*.sh; do sh \"$f\" || exit 1; done"),
            expect: Some("DELIBERATE_FAIL"),
            env: Some(&leaky),
            ..Run::default()
        },
    );
    assert_eq!((code, &r["reason"]), (1, &json!("base-passes")), "{r}");
    assert!(!root.join("side-effect-marker.tmp").exists());

    // A pure rename deletes the old path in base, and +x mode bits survive the overlay.
    let (_t, root) = repo(&[
        ("test/old_fail.sh", "echo OLD_FAIL; exit 1\n"),
        ("test/run-check.sh", "#!/bin/sh\nexit 0\n"),
    ]);
    git(&root, &["checkout", "-q", "-b", "rename-and-chmod"]);
    git(&root, &["mv", "test/old_fail.sh", "test/new_pass.sh"]);
    put(&root, "test/new_pass.sh", "exit 0\n");
    put_exec(&root, "test/run-check.sh", "#!/bin/sh\nexit 0\n");
    let (code, r) = prove(
        &root,
        Run {
            base: Some("main"),
            test: Some("./test/run-check.sh && sh test/new_pass.sh && test ! -e test/old_fail.sh"),
            expect: Some("OLD_FAIL"),
            ..Run::default()
        },
    );
    assert_eq!((code, &r["reason"]), (1, &json!("base-passes")), "{r}");

    // A base killed by a signal, or exiting 137, is a setup error even when --expect matches.
    for crash in ["kill -9 $$", "exit 137"] {
        let (_t, root) = repo(&[("app.cfg", "crash=true\n")]);
        git(&root, &["checkout", "-q", "-b", "fix-crash"]);
        put(&root, "app.cfg", "crash=false\n");
        put(
            &root,
            "test/app_test.sh",
            &format!("if grep -q crash=true app.cfg; then echo EXPECTED_MSG >&2; {crash}; fi\n"),
        );
        let (code, r) = prove(
            &root,
            Run {
                base: Some("main"),
                test: Some("sh test/app_test.sh"),
                expect: Some("EXPECTED_MSG"),
                ..Run::default()
            },
        );
        assert_eq!(
            (code, &r["reason"]),
            (3, &json!("setup-error")),
            "{crash}: {r}"
        );
    }

    // A dangling symlink in base is never written through when the overlay replaces it.
    let outside = tempfile::tempdir().unwrap();
    let escaped = outside.path().join("escaped.txt");
    let (_t, root) = repo(&[("test/ok.sh", "exit 0\n")]);
    symlink(&escaped, root.join("test/dangling_test.sh")).unwrap();
    commit(&root, "dangling symlink");
    git(&root, &["checkout", "-q", "-b", "replace-symlink"]);
    fs::remove_file(root.join("test/dangling_test.sh")).unwrap();
    put(&root, "test/dangling_test.sh", "echo pwned\n");
    let (code, r) = prove(
        &root,
        Run {
            base: Some("HEAD~1"),
            test: Some("true"),
            expect: Some("x"),
            ..Run::default()
        },
    );
    assert_eq!((code, &r["reason"]), (3, &json!("setup-error")), "{r}");
    assert!(
        !escaped.exists(),
        "symlink destination must never be written"
    );
}

// prove.test.mjs live-repo polish #5/#6 + Astra #5b: which base failures count as causal.
#[test]
fn bug_contrast_setup_error_classification_for_banners_exit_127_and_go_build_failed() {
    let (_t, root) = repo(&[("app.cfg", "broken=true\n")]);
    git(&root, &["checkout", "-q", "-b", "fix-syn"]);
    put(&root, "app.cfg", "broken=false\n");
    let cases: [(&str, &str, &str, i32); 7] = [
        // (stdout line, stderr line + exit, --expect, want exit)
        (
            "running order total tests",
            "echo 'SyntaxError: invalid syntax' >&2; exit 1",
            "order total",
            3,
        ),
        (
            "running order total tests",
            "echo 'SyntaxError: invalid syntax' >&2; exit 1",
            "SyntaxError: invalid syntax",
            0,
        ),
        (
            "SyntaxError: order total banner",
            "echo 'SyntaxError: invalid syntax' >&2; exit 1",
            "SyntaxError: order total",
            3,
        ),
        (
            "SyntaxError: order total banner",
            "echo 'SyntaxError: invalid syntax' >&2; exit 1",
            "SyntaxError",
            3,
        ),
        (
            "# FileNotFoundError: [Errno 2] conf.yml",
            "exit 1",
            "FileNotFoundError: [Errno 2] conf.yml",
            0,
        ),
        (
            "",
            "echo 'ImportError: cannot import foo from bar' >&2; exit 127",
            "ImportError: cannot import foo from bar",
            3,
        ),
        (
            "",
            "echo 'ModuleNotFoundError: No module named x' >&2; exit 1",
            "No module named x",
            3,
        ),
    ];
    for (out, err, expect, want) in cases {
        put(
            &root,
            "test/app_test.sh",
            &format!("if grep -q broken=true app.cfg; then echo '{out}'; {err}; fi\n"),
        );
        let (code, r) = prove(
            &root,
            Run {
                base: Some("main"),
                test: Some("sh test/app_test.sh"),
                expect: Some(expect),
                ..Run::default()
            },
        );
        assert_eq!(code, want, "expect={expect}: {r}");
        if want == 3 {
            assert_eq!(r["reason"], json!("setup-error"), "expect={expect}: {r}");
        }
    }

    // Go `FAIL pkg [build failed]` on base is a setup error, never a causal proof.
    let shim = tempfile::tempdir().unwrap();
    put_exec(
        shim.path(),
        "go",
        "#!/bin/sh\nif [ \"$1\" = test ]; then\n  if ! grep -q NewFunc calc.go; then\n    echo './calc_test.go:3: undefined: NewFunc' >&2\n    printf 'FAIL\\texample.com/b [build failed]\\n'\n    exit 2\n  fi\n  printf 'ok  \\texample.com/b\\t0.001s\\n'\n  exit 0\nfi\nexit 2\n",
    );
    let (_t, go) = repo(&[
        ("go.mod", "module example.com/b\n\ngo 1.21\n"),
        (
            "calc.go",
            "package b\nfunc Add(a, b int) int { return a + b }\n",
        ),
    ]);
    git(&go, &["checkout", "-q", "-b", "add-newfunc"]);
    put(
        &go,
        "calc.go",
        "package b\nfunc Add(a, b int) int { return a + b }\nfunc NewFunc() int { return 7 }\n",
    );
    put(&go, "calc_test.go", "package b\nimport \"testing\"\nfunc TestNew(t *testing.T) { if NewFunc() != 7 { t.Fatal(\"bad\") } }\n");
    let env = host_env(&[("PATH", &path_with(shim.path()))]);
    let (code, r) = prove(
        &go,
        Run {
            base: Some("main"),
            test: Some("go test ./..."),
            expect: Some("build failed"),
            env: Some(&env),
            ..Run::default()
        },
    );
    assert_eq!((code, &r["reason"]), (3, &json!("setup-error")), "{r}");
    assert!(
        r["base"]["setupError"]
            .as_str()
            .unwrap_or("")
            .contains("[build failed]"),
        "{r}"
    );
}

// prove.test.mjs G1/G2 polyglot: Python unittest contrast + pytest zero-flag; Go via a fake `go`.
#[test]
fn polyglot_python_and_go_repos_prove_offline() {
    let (_t, py) = repo(&[
        ("pyproject.toml", "[project]\nname = \"demo\"\n[tool.pytest.ini_options]\npythonpath = [\".\"]\n"),
        (
            "pdd.json",
            r#"{"verify":{"paths":[{"id":"py-pkg","when":["pkg/**/*.py"],"run":"python3 -m unittest discover -s tests"}]}}"#,
        ),
        ("pkg/__init__.py", ""),
        ("pkg/tax.py", "def calc(cents):\n    return cents\n"),
        (
            "tests/test_tax.py",
            "import unittest\nfrom pkg.tax import calc\nclass T(unittest.TestCase):\n    def test_calc(self):\n        self.assertEqual(calc(100), 100)\n",
        ),
    ]);
    git(&py, &["checkout", "-q", "-b", "fix-tax"]);
    put(&py, "pkg/tax.py", "def calc(cents):\n    if cents < 0:\n        raise ValueError('NEGATIVE_CENTS')\n    return cents\n");
    put(
        &py,
        "tests/test_tax.py",
        "import unittest\nfrom pkg.tax import calc\nclass T(unittest.TestCase):\n    def test_calc(self):\n        self.assertEqual(calc(100), 100)\n    def test_neg(self):\n        with self.assertRaisesRegex(ValueError, 'NEGATIVE_CENTS'):\n            calc(-1)\n",
    );
    let (code, r) = prove(
        &py,
        Run {
            base: Some("main"),
            test: Some("python3 -m unittest tests/test_tax.py"),
            expect: Some("ValueError not raised"),
            ..Run::default()
        },
    );
    assert_eq!(code, 0, "{r}");
    let shim = tempfile::tempdir().unwrap();
    put_exec(
        shim.path(),
        "pytest",
        "#!/bin/sh\nexec python3 -m unittest discover -s tests\n",
    );
    let env = host_env(&[("PATH", &path_with(shim.path()))]);
    let (code, r) = prove(
        &py,
        Run {
            env: Some(&env),
            ..Run::default()
        },
    );
    assert_eq!((code, &r["test"]["command"]), (0, &json!("pytest")), "{r}");

    let go_shim = tempfile::tempdir().unwrap();
    put_exec(
        go_shim.path(),
        "go",
        "#!/bin/sh\nif [ \"$1\" = test ] && [ -f calc.go ] && [ -f calc_test.go ]; then\n  if grep -q 'a - b' calc.go; then\n    echo '--- FAIL: TestAdd (0.00s)'\n    echo '    calc_test.go:3: WANT_FIVE got -1'\n    printf 'FAIL\\texample.com/demo\\t0.001s\\n'\n    exit 1\n  fi\n  printf 'ok  \\texample.com/demo\\t0.001s\\n'\n  exit 0\nfi\necho \"unexpected fake go invocation: $*\" >&2\nexit 2\n",
    );
    let (_t, go) = repo(&[
        ("go.mod", "module example.com/demo\n\ngo 1.21\n"),
        (
            "pdd.json",
            r#"{"verify":{"paths":[{"id":"go-pkg","when":["**/*.go"],"run":"go test ./..."}]}}"#,
        ),
        (
            "calc.go",
            "package demo\nfunc Add(a, b int) int { return a - b }\n",
        ),
    ]);
    assert_eq!(
        detect_repo_test_command(&go).as_deref(),
        Some("go test ./...")
    );
    git(&go, &["checkout", "-q", "-b", "fix-add"]);
    put(
        &go,
        "calc.go",
        "package demo\nfunc Add(a, b int) int { return a + b }\n",
    );
    put(&go, "calc_test.go", "package demo\nimport \"testing\"\nfunc TestAdd(t *testing.T) { if got := Add(2, 3); got != 5 { t.Fatalf(\"WANT_FIVE got %d\", got) } }\n");
    let env = host_env(&[("PATH", &path_with(go_shim.path()))]);
    let (code, r) = prove(
        &go,
        Run {
            base: Some("main"),
            test: Some("go test ./..."),
            expect: Some("WANT_FIVE"),
            env: Some(&env),
            ..Run::default()
        },
    );
    assert_eq!(code, 0, "{r}");
    assert_eq!(r["overlayPaths"], json!(["calc_test.go"]));
    let (code, r) = prove(
        &go,
        Run {
            env: Some(&env),
            ..Run::default()
        },
    );
    assert_eq!(
        (code, &r["test"]["command"]),
        (0, &json!("go test ./...")),
        "{r}"
    );
    assert!(fs::read_to_string(go.join("calc.go"))
        .unwrap()
        .contains("a + b"));
}

// prove.test.mjs live-repo polish #2/#3/#4 + #3723 summary: verify receipt fields.
#[test]
fn verify_receipt_reports_auto_detected_config_scope_summary_and_overlay_union() {
    // Warning lines never shadow the real pass/fail summary line.
    let summary = summarize_test_output(
        "============================= test session starts ==============================\ncollected 12 items\ntests/test_app.py ............ [100%]\n======================== 12 passed, 1 warning in 0.42s =========================\n",
        "PytestWarning: (rm_rf) error removing /tmp/x\nDeprecationWarning: legacy error hook\nWARN: cleanup error ignored\n",
        "",
        false,
        "",
    );
    assert!(
        summary.contains("12 passed, 1 warning in 0.42s"),
        "{summary}"
    );
    assert!(
        !summary.contains("Warning") && !summary.contains("WARN"),
        "{summary}"
    );

    // No pdd.json verify -> auto-detected command; pdd.json is not a surface; dirty scope.
    let (_t, root) = repo(&[
        ("requirements.txt", "\n"),
        ("tests/test_ok.py", "import unittest\nclass T(unittest.TestCase):\n    def test_ok(self):\n        self.assertEqual(1, 1)\n"),
    ]);
    git(&root, &["checkout", "-q", "-b", "feat-polish"]);
    put(&root, "pdd.json", "{}\n");
    let (code, r) = prove(
        &root,
        Run {
            base: Some("main"),
            ..Run::default()
        },
    );
    assert_eq!(code, 0, "{r}");
    assert_eq!(r["configSource"], json!("auto-detected"));
    assert_eq!(
        r["test"]["command"],
        json!("python3 -m unittest discover -s tests")
    );
    assert_eq!(r["changedSurfaces"], json!([]));
    assert_eq!(
        (&r["dirty"], &r["proofScope"]),
        (&json!(true), &json!("working-tree"))
    );
    assert!(
        r["test"]["summary"].as_str().unwrap_or("").contains("OK"),
        "{r}"
    );

    // --overlay unions fixture globs with changed test files.
    let (_t, bc) = repo(&[
        ("lib.cfg", "1\n"),
        ("test/a_test.sh", "[ \"$(cat lib.cfg)\" = 1 ] || exit 1\n"),
    ]);
    git(&bc, &["checkout", "-q", "-b", "fix-with-fixture"]);
    put(&bc, "lib.cfg", "2\n");
    put(&bc, "data/expected.txt", "2\n");
    put(
        &bc,
        "test/a_test.sh",
        "[ \"$(cat lib.cfg)\" = \"$(cat data/expected.txt)\" ] || { echo EXPECTED_A; exit 1; }\n",
    );
    let (code, r) = prove(
        &bc,
        Run {
            base: Some("main"),
            test: Some("sh test/a_test.sh"),
            expect: Some("EXPECTED_A"),
            overlay: Some("data/**"),
            ..Run::default()
        },
    );
    assert_eq!(code, 0, "{r}");
    assert_eq!(
        r["overlayPaths"],
        json!(["data/expected.txt", "test/a_test.sh"])
    );
}

// prove.test.mjs #3723: missing runners are Not proved; real failures stay Failed.
#[test]
fn missing_runners_are_not_proved_while_real_failures_stay_failed() {
    let docs_repo = |test_cmd: &str| {
        let cfg = json!({"verify": {"test": test_cmd, "paths": []}}).to_string();
        let (t, root) = repo(&[("pdd.json", cfg.as_str()), ("README.md", "# Demo\n")]);
        git(&root, &["checkout", "-q", "-b", "doc-edit"]);
        put(&root, "README.md", "# Demo v2\n");
        (t, root)
    };
    for (cmd, want_exit, want_not_proved) in [
        ("echo '/usr/bin/python3: No module named pytest' >&2; exit 1", 3, true),
        (
            "if grep -q v2 README.md; then echo 'not ok 1 - handles missing tool'; echo '  error: sh: 1: foo: command not found'; echo '# fail 1'; exit 1; else echo 'ok 1 - handles missing tool'; fi",
            1,
            false,
        ),
        ("echo '=== 12 passed, 1 warning in 0.42s ==='; echo 'PytestWarning: (rm_rf) error removing /tmp/x' >&2", 0, false),
    ] {
        let (_t, root) = docs_repo(cmd);
        let (code, r) = prove(&root, Run { base: Some("main"), ..Run::default() });
        assert_eq!(code, want_exit, "{cmd}: {r}");
        // Rust omits `notProved` when it is false.
        assert_eq!(r["test"]["notProved"] == json!(true), want_not_proved, "{cmd}: {r}");
        if want_exit == 0 {
            let summary = r["test"]["summary"].as_str().unwrap_or("");
            assert!(summary.contains("12 passed") && !summary.contains("PytestWarning"), "{summary}");
        }
    }

    // A verify.paths recipe whose tool is missing is Not proved, not Failed.
    let (_t, root) = repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","paths":[{"id":"missing-tool","when":["src/**"],"run":"pdd_definitely_missing_binary_xyz --check"}]}}"#,
        ),
        ("src/a.sh", "echo 1\n"),
    ]);
    git(&root, &["checkout", "-q", "-b", "edit-a"]);
    put(&root, "src/a.sh", "echo 2\n");
    let (code, r) = prove(
        &root,
        Run {
            base: Some("main"),
            ..Run::default()
        },
    );
    assert_eq!(code, 3, "{r}");
    assert_eq!(r["paths"][0]["status"], json!("not-proved"));
    assert!(has_reason(&r, "[verify-path-runner-unavailable]"), "{r}");

    // Python repo with no pytest anywhere on PATH -> exit 127 -> Not proved with a Fix line.
    let (_t, py) = repo(&[
        ("pyproject.toml", "[project]\nname = \"demo\"\n"),
        (
            "tests/test_ok.py",
            "def test_ok():\n    assert 1 + 1 == 2\n",
        ),
    ]);
    git(&py, &["checkout", "-q", "-b", "touch-test"]);
    put(
        &py,
        "tests/test_ok.py",
        "def test_ok():\n    assert 2 + 2 == 4\n",
    );
    let empty_bin = tempfile::tempdir().unwrap();
    let env = host_env(&[("PATH", empty_bin.path().to_str().unwrap())]);
    let (code, r) = prove(
        &py,
        Run {
            base: Some("main"),
            env: Some(&env),
            ..Run::default()
        },
    );
    assert_eq!(code, 3, "{r}");
    assert_eq!(
        (&r["test"]["exitCode"], &r["test"]["notProved"]),
        (&json!(127), &json!(true)),
        "{r}"
    );
    assert_eq!(r["proofTiers"]["simulated"]["status"], json!("Not proved"));
    assert!(
        reasons(&r)
            .iter()
            .any(|x| x.contains("[test-runner-unavailable]") && x.contains("Fix:")),
        "{r}"
    );
}

// prove.test.mjs #3633: adversarial tier runs and failure.
#[test]
fn proof_tiers_report_adversarial_runs_and_failures() {
    for (paths, want_exit, real_host, adversarial) in [
        (
            r#"[{"id":"cli-smoke","tier":"real-host","when":["src/**"],"run":"true"},{"id":"break-it","tier":"adversarial","when":["src/**"],"run":"true"}]"#,
            0,
            "Proved",
            "Proved",
        ),
        (
            r#"[{"id":"break-it","scope":"adversarial","when":["src/**"],"run":"exit 1"}]"#,
            1,
            "Not proved",
            "Failed",
        ),
    ] {
        let cfg = format!(r#"{{"verify":{{"test":"true","paths":{paths}}}}}"#);
        let (_t, root) = repo(&[("pdd.json", cfg.as_str()), ("src/app.sh", "echo ok\n")]);
        git(&root, &["checkout", "-q", "-b", "feat"]);
        put(&root, "src/app.sh", "echo ok2\n");
        commit(&root, "touch app");
        let (code, r) = prove(&root, Run::default());
        assert_eq!(code, want_exit, "{r}");
        let tiers = &r["proofTiers"];
        assert_eq!(
            (
                &tiers["simulated"]["status"],
                &tiers["realHost"]["status"],
                &tiers["adversarial"]["status"]
            ),
            (&json!("Proved"), &json!(real_host), &json!(adversarial)),
            "{r}"
        );
        assert_eq!(tiers["adversarial"]["runs"], json!(["break-it"]));
    }
}

// prove.test.mjs REG-004: --focused skips verify.test only when verify.paths covers everything.
#[test]
fn focused_mode_runs_full_suite_for_unmapped_surfaces() {
    let (_t, root) = repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"echo ran > .full-suite-ran","paths":[{"id":"src-only","when":["src/**"],"run":"true"}]}}"#,
        ),
        ("src/app.sh", "echo 1\n"),
        ("other/unmapped.sh", "echo 1\n"),
    ]);
    let focused = || Run {
        base: Some("main"),
        opts: ProveOptions {
            focused: true,
            ..ProveOptions::default()
        },
        ..Run::default()
    };
    git(&root, &["checkout", "-q", "-b", "feat-mapped"]);
    put(&root, "src/app.sh", "echo 2\n");
    commit(&root, "mapped");
    let (code, r) = prove(&root, focused());
    assert_eq!(code, 0, "{r}");
    assert!(r["test"].is_null());
    assert!(!root.join(".full-suite-ran").exists());

    git(&root, &["checkout", "-q", "-b", "feat-unmapped", "main"]);
    put(&root, "other/unmapped.sh", "echo 2\n");
    commit(&root, "unmapped");
    let (code, r) = prove(&root, focused());
    assert_eq!(code, 3, "{r}");
    assert!(
        r["test"].is_null(),
        "focused mode skips repo-wide verify.test even when surfaces are unmapped (#3972)"
    );
    assert!(
        !root.join(".full-suite-ran").exists(),
        "focused mode must not run verify.test for unmapped surfaces (#3972)"
    );
}

/// A `.venv/bin/pytest` stand-in (python3 only) that runs `test_*` functions, prints pytest -v
/// lines, and writes JUnit XML when `--junitxml=` is passed.
const PYTEST_SHIM: &str = r#"#!/usr/bin/env python3
import importlib.util, sys, traceback
from xml.sax.saxutils import escape
junit = None
files = []
for a in sys.argv[1:]:
    if a.startswith("--junitxml="): junit = a.split("=", 1)[1]
    elif a.startswith("-"): continue
    else: files.append(a)
passed = failed = 0
cases = []
for f in files:
    spec = importlib.util.spec_from_file_location("m", f)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    for name in sorted(dir(mod)):
        fn = getattr(mod, name)
        if not name.startswith("test_") or not callable(fn): continue
        try:
            fn(); passed += 1; print(f"{f}::{name} PASSED")
            cases.append(f'<testcase classname="{escape(f)}" name="{escape(name)}" time="0.001"/>')
        except Exception as exc:
            failed += 1; print(f"{f}::{name} FAILED"); traceback.print_exc()
            cases.append(f'<testcase classname="{escape(f)}" name="{escape(name)}" time="0.001"><failure message="{escape(str(exc))}"/></testcase>')
if junit:
    with open(junit, "w", encoding="utf-8") as fh:
        fh.write(f'<?xml version="1.0" encoding="utf-8"?><testsuite name="pytest" tests="{passed + failed}" failures="{failed}" errors="0" skipped="0">{"".join(cases)}</testsuite>')
parts = ([f"{failed} failed"] if failed else []) + ([f"{passed} passed"] if passed else [])
print(f"=== {', '.join(parts) or 'no tests ran'} in 0.01s ===")
sys.exit(1 if failed else 0)
"#;

const CALC_PY: &str = "def add(a: int, b: int) -> int:\n    return a + b\n\ndef clamp(v: int, lo: int, hi: int) -> int:\n    return min(hi, max(lo, v))\n";
