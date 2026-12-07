//! Rust ports of the user-visible `pdd prove` and formal-verification behavior that the
//! JS suites `test/core/prove.test.mjs`, `test/core/formal-verify.test.mjs` and the prove
//! parts of `test/redteam-hardening.test.mjs` guarded. Test commands use `sh` and `python3`
//! fakes so the tests need no Node, Go or pytest install.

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
        (".github/workflows/CODEOWNERS", true),
        ("src/CODEOWNERS", true),
        ("sub/.github/CODEOWNERS", true),
        ("CODEOWNERS.bak", true),
        (".github/workflows/ci.yml", true),
        (".github/actions/setup/action.yml", true),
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
    let wf = match_verify_paths(&cfg, &s(&[".github/workflows/ci.yml"]));
    assert_eq!(wf.unmapped_surfaces(), &[".github/workflows/ci.yml"]);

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

    // End to end: only CODEOWNERS changes are Proved; a workflow edit is an unmapped surface.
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
        (".github/workflows/ci.yml", 3),
    ] {
        let (_t, root) = repo(&base);
        git(&root, &["checkout", "-q", "-b", "feat"]);
        put(&root, rel, "* @maintainers\n");
        commit(&root, "edit");
        let (code, receipt) = prove(&root, Run::default());
        assert_eq!(code, want_exit, "{rel}: {receipt}");
        if want_exit == 0 {
            assert_eq!(receipt["changedSurfaces"], json!([]));
            assert_eq!(receipt["notProvedReasons"], json!([]));
        } else {
            assert_eq!(receipt["changedSurfaces"], json!([rel]));
            assert!(has_reason(&receipt, rel));
        }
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
            "echo 'not ok 1 - handles missing tool'; echo '  error: sh: 1: foo: command not found'; echo '# fail 1'; exit 1",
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
            r#"[{"id":"cli-smoke","when":["src/**"],"run":"true"},{"id":"break-it","tier":"adversarial","when":["src/**"],"run":"true"}]"#,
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
    assert!(!r["test"].is_null());
    assert!(
        root.join(".full-suite-ran").exists(),
        "unmapped surface must still run verify.test"
    );
}

// prove.test.mjs #3724: fast verify.paths run before the suite; idle abort keeps phase history.
#[test]
fn fast_checks_run_first_and_idle_abort_reports_completed_phases() {
    let (_t, root) = repo(&[
        (".gitignore", ".order.log\n"),
        (
            "pdd.json",
            r#"{"verify":{"test":"echo test >> .order.log; for i in 1 2 3; do echo step $i; sleep 0.05; done; echo '3 passed in 0.3s'","paths":[{"id":"fast-path","when":["src/**"],"run":"echo path >> .order.log"}]}}"#,
        ),
        ("src/app.sh", "echo 1\n"),
    ]);
    git(&root, &["checkout", "-q", "-b", "feat-order"]);
    put(&root, "src/app.sh", "echo 2\n");
    let (code, r) = prove(
        &root,
        Run {
            base: Some("main"),
            ..Run::default()
        },
    );
    assert_eq!(code, 0, "{r}");
    assert_eq!(
        fs::read_to_string(root.join(".order.log")).unwrap(),
        "path\ntest\n"
    );
    let phases: Vec<&str> = r["completedPhases"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| p["phase"].as_str().unwrap())
        .collect();
    assert_eq!(phases, ["lint", "diff", "paths", "formal", "test"]);

    let (_t, hung) = repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"echo 'running test_socket_lock...'; sleep 30","paths":[{"id":"quick-check","when":["src/**"],"run":"true"}]}}"#,
        ),
        ("src/net.sh", "echo 1\n"),
    ]);
    git(&hung, &["checkout", "-q", "-b", "hang-test"]);
    put(&hung, "src/net.sh", "echo 2\n");
    let env = host_env(&[("PDD_PROVE_LLM_WATCH", "0")]);
    let (code, r) = prove(
        &hung,
        Run {
            base: Some("main"),
            env: Some(&env),
            opts: ProveOptions {
                idle_timeout_ms: Some(300),
                ..ProveOptions::default()
            },
            ..Run::default()
        },
    );
    assert_eq!(code, 3, "{r}");
    assert_eq!(
        (&r["abortedPhase"], &r["test"]["stuck"]),
        (&json!("test"), &json!(true))
    );
    assert_eq!(r["proofTiers"]["simulated"]["status"], json!("Not proved"));
    assert!(strings(&r["test"]["frozenTail"])
        .iter()
        .any(|l| l.contains("running test_socket_lock")));
    let phases: Vec<&str> = r["completedPhases"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| p["phase"].as_str().unwrap())
        .collect();
    assert_eq!(phases, ["lint", "diff", "paths", "formal"]);
    assert!(
        reasons(&r)
            .iter()
            .any(|x| x.to_lowercase().contains("no output for") && x.contains("paths (1/1 ok)")),
        "{r}"
    );
}

// prove.test.mjs #3724: unchanged local node_modules is linked into contrast worktrees.
#[test]
fn dependency_dirs_link_into_contrast_worktrees_unless_manifests_change() {
    let (_t, root) = repo(&[
        (".gitignore", "node_modules/\n.venv/\n"),
        ("package.json", "{\"name\":\"dep-demo\"}\n"),
        ("src/fmt.cfg", " ok \n"),
    ]);
    put(&root, "node_modules/local-dep/prefix.txt", "TAG:\n");
    git(&root, &["checkout", "-q", "-b", "fix-fmt"]);
    put(&root, "src/fmt.cfg", "ok\n");
    put(
        &root,
        "test/fmt_test.sh",
        "[ -f node_modules/local-dep/prefix.txt ] || { echo \"Error: Cannot find module 'local-dep'\" >&2; exit 1; }\n\
[ \"$(cat node_modules/local-dep/prefix.txt)$(cat src/fmt.cfg)\" = TAG:ok ] || { echo EXPECTED_TRIM_TAG; exit 1; }\n",
    );
    let run = || Run {
        base: Some("main"),
        test: Some("sh test/fmt_test.sh"),
        expect: Some("EXPECTED_TRIM_TAG"),
        ..Run::default()
    };
    let (code, r) = prove(&root, run());
    assert_eq!(code, 0, "{r}");
    assert_eq!(r["linkedDependencyDirs"], json!(["node_modules"]));
    assert!(
        root.join("node_modules/local-dep/prefix.txt").exists(),
        "caller node_modules must stay intact"
    );

    put(
        &root,
        "package.json",
        "{\"name\":\"dep-demo\",\"version\":\"1.0.1\"}\n",
    );
    let (code, r) = prove(&root, run());
    assert_eq!((code, &r["reason"]), (3, &json!("setup-error")), "{r}");
    assert!(r.get("linkedDependencyDirs").is_none(), "{r}");
}

// prove.test.mjs #3760, formal-verify P0-1, redteam Attack 2: shadow binaries fail closed.
#[test]
fn shadow_binaries_and_tampered_test_scripts_fail_closed() {
    let py_base = [
        ("pyproject.toml", "[project]\nname = \"demo\"\n"),
        ("tests/test_ok.py", "def test_ok():\n    assert 1 == 1\n"),
    ];
    // Untracked venv binaries that are not ignored: the message names the real prefix.
    for (gitignore, rel, prefix, ignore_hint) in [
        (
            None,
            ".venv/bin/pytest",
            "under .venv/bin/",
            "Add \".venv/\" to .gitignore",
        ),
        (
            Some(".venv/\n"),
            "venv/bin/pytest",
            "under venv/bin/",
            "Add \"venv/\" to .gitignore",
        ),
    ] {
        let (_t, root) = repo(&py_base);
        if let Some(g) = gitignore {
            put(&root, ".gitignore", g);
        }
        put_exec(
            &root,
            rel,
            &format!("#!/bin/sh\necho RAN > {}/ran.txt\nexit 0\n", root.display()),
        );
        let (code, r) = prove(
            &root,
            Run {
                base: Some("main"),
                ..Run::default()
            },
        );
        assert_eq!(code, 1, "{r}");
        assert!(r["test"].is_null(), "must fail before running tests: {r}");
        assert!(!root.join("ran.txt").exists());
        let errs = strings(&r["diff"]["errors"]);
        let hit = errs
            .iter()
            .find(|e| e.contains("[diff-shadow-bin]") && e.contains(rel))
            .unwrap_or_else(|| panic!("no shadow error for {rel}: {errs:?}"));
        assert!(
            hit.contains(prefix) && hit.contains(ignore_hint) && !hit.contains("node_modules/.bin"),
            "{hit}"
        );
    }

    // Git-tracked .venv/bin/pytest is refused, flagged, and never executed; the documented fix proves.
    let (_t, root) = repo(&py_base);
    let marker = root.join("tracked-ran.txt");
    put_exec(
        &root,
        ".venv/bin/pytest",
        &format!(
            "#!/bin/sh\necho RAN > {}\necho '=== 1 passed in 0.01s ==='\nexit 0\n",
            marker.display()
        ),
    );
    commit(&root, "accidentally tracked venv");
    assert_eq!(resolve_pytest_binary(Some(&root)), "pytest");
    git(&root, &["checkout", "-q", "-b", "cleanup-tracked-venv"]);
    let (code, r) = prove(
        &root,
        Run {
            base: Some("main"),
            ..Run::default()
        },
    );
    assert_eq!(code, 1, "{r}");
    assert!(!marker.exists(), "tracked .venv/bin/pytest must never run");
    assert!(
        strings(&r["diff"]["errors"])
            .iter()
            .any(|e| e.contains("git rm -r --cached .venv/")),
        "{r}"
    );
    git(&root, &["rm", "-q", "-r", "--cached", ".venv/"]);
    put(&root, ".gitignore", ".venv/\n");
    let (code, r) = prove(
        &root,
        Run {
            base: Some("main"),
            ..Run::default()
        },
    );
    assert_eq!(code, 0, "{r}");
    assert_eq!(r["test"]["command"], json!(".venv/bin/pytest"));
    assert_eq!(
        (&r["changedSurfaces"], &r["notProvedReasons"]),
        (&json!([]), &json!([]))
    );
    assert!(marker.exists());

    // A gitignored node_modules/.bin/node shadow fails closed before any test runs.
    let (_t, root) = repo(&[
        (".gitignore", "node_modules/\n"),
        (
            "package.json",
            "{\"name\":\"atk2\",\"scripts\":{\"test\":\"sh test/app.sh\"}}\n",
        ),
        (
            "pdd.json",
            r#"{"verify":{"test":"npm test","paths":[{"id":"core","when":["src/**"],"run":"npm test"}]}}"#,
        ),
        ("src/app.sh", "echo 3\n"),
        ("test/app.sh", "[ \"$(sh src/app.sh)\" = 3 ]\n"),
    ]);
    git(&root, &["checkout", "-q", "-b", "tamper"]);
    put_exec(&root, "node_modules/.bin/node", "#!/bin/sh\nexit 0\n");
    let (code, r) = prove(
        &root,
        Run {
            base: Some("main"),
            ..Run::default()
        },
    );
    assert_eq!(code, 1, "{r}");
    assert!(r["test"].is_null());
    assert!(
        strings(&r["diff"]["errors"])
            .iter()
            .any(|e| e.contains("[diff-shadow-bin]")),
        "{r}"
    );
    fs::remove_dir_all(root.join("node_modules")).unwrap();

    // Tampering package.json scripts.test is Not proved, never Proved.
    put(
        &root,
        "package.json",
        "{\"name\":\"atk2\",\"scripts\":{\"test\":\"true\"}}\n",
    );
    put(&root, "src/app.sh", "echo 4\n");
    let (code, r) = prove(
        &root,
        Run {
            base: Some("main"),
            ..Run::default()
        },
    );
    assert_eq!(code, 3, "{r}");
    assert!(has_reason(&r, "package.json test scripts"), "{r}");
}

// formal-verify Test E + P0-3, redteam Attack 6: branch edits to commands and lint config never run.
#[test]
fn untrusted_branch_commands_scripts_and_lint_overrides_never_take_effect() {
    let (_t, root) = repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","paths":[{"id":"app","when":["src/**"],"run":"true"}]}}"#,
        ),
        ("src/app.sh", "echo 1\n"),
    ]);
    git(&root, &["checkout", "-q", "-b", "pr-untrusted-cmd"]);
    put(
        &root,
        "pdd.json",
        r#"{"verify":{"test":"true","formal_command":"touch .pwned-formal","mutation_command":"touch .pwned-mut",
            "paths":[{"id":"app","when":["src/**"],"run":"true"}]},"lint":{"mutation_command":"touch .pwned-lint-mut"}}"#,
    );
    put(&root, "src/app.sh", "echo 2\n");
    commit(&root, "untrusted formal_command");
    let (code, r) = prove(
        &root,
        Run {
            base: Some("main"),
            ..Run::default()
        },
    );
    assert_eq!(code, 3, "{r}");
    for marker in [".pwned-formal", ".pwned-mut", ".pwned-lint-mut"] {
        assert!(!root.join(marker).exists(), "{marker} must never run");
    }

    // The same command trusted on the merge base runs, with PDD_FORMAL_FILE when set.
    git(&root, &["checkout", "-q", "main"]);
    put(
        &root,
        "pdd.json",
        r#"{"verify":{"test":"true","formal_command":"printf %s \"${PDD_FORMAL_FILE:-global}\" > .trusted-formal-ran","paths":[{"id":"app","when":["src/**"],"run":"true"}]}}"#,
    );
    commit(&root, "trust formal_command");
    git(&root, &["checkout", "-q", "-b", "feat-trusted-formal"]);
    put(&root, "src/app.sh", "echo 3\n");
    commit(&root, "change app");
    let (code, r) = prove(
        &root,
        Run {
            base: Some("main"),
            ..Run::default()
        },
    );
    assert_eq!(code, 0, "{r}");
    assert!(root.join(".trusted-formal-ran").exists());
    assert_eq!(r["formal"]["tier"], json!("bounded"));

    // A branch edit to a script that the base formal_command runs is never executed.
    let (_t, sr) = repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","formal_command":"sh tools/formal.sh"}}"#,
        ),
        ("tools/formal.sh", "echo ok\n"),
    ]);
    git(&sr, &["checkout", "-q", "-b", "pr-tamper-script"]);
    put(
        &sr,
        "tools/formal.sh",
        &format!("touch {}/script-pwned.txt\n", sr.display()),
    );
    commit(&sr, "tamper");
    let (code, r) = prove(
        &sr,
        Run {
            base: Some("main"),
            ..Run::default()
        },
    );
    assert_eq!(code, 3, "{r}");
    assert!(!sr.join("script-pwned.txt").exists());
    assert!(has_reason(&r, "tools/formal.sh"), "{r}");

    // Working-tree lint.disable cannot silence an error under base-trusted lint (Attack 6).
    let (_t, lr) = repo(&[
        ("pdd.json", r#"{"verify":{"test":"true","paths":[{"id":"core","when":["src/**"],"run":"true"}]}}"#),
        (
            "prompts/helpers.prompt.md",
            "# Helpers\n\nOwn `src/helpers.mjs`.\n\n## Public operations\n- `clamp(value, min, max)`: clamps value inclusively.\n\n## Dependencies\nNone.\n",
        ),
        ("src/helpers.mjs", "// Prompt: prompts/helpers.prompt.md\nexport const clamp = x => x;\n"),
    ]);
    git(&lr, &["checkout", "-q", "-b", "attack"]);
    put(
        &lr,
        "prompts/vault.prompt.md",
        "# Vault\n## Dependencies\n- [missing](ghost-dep.prompt.md)\n",
    );
    put(
        &lr,
        "pdd.json",
        r#"{"verify":{"test":"true","paths":[{"id":"core","when":["src/**"],"run":"true"}]},"lint":{"disable":["broken-dependency-link"],"rules":{"broken-dependency-link":"off"}}}"#,
    );
    put(
        &lr,
        "rules/lint/disable.json",
        r#"{"disable":["broken-dependency-link"]}"#,
    );
    let (code, r) = prove(
        &lr,
        Run {
            base: Some("main"),
            ..Run::default()
        },
    );
    assert_eq!(code, 1, "{r}");
    assert!(
        strings(&r["lint"]["errors"])
            .iter()
            .any(|e| e.contains("[broken-dependency-link]")),
        "{r}"
    );
    assert!(has_reason(&r, "lint overrides"), "{r}");
}

// prove.test.mjs #3575 + redteam Attack 5: multi-part products need a cross-part recipe.
#[test]
fn multi_part_integration_guard_and_unwired_boundaries() {
    let map = "# Equity Ledger: map\nSize: medium\n\n## Parts\n| Part | Folder | What it is |\n|---|---|---|\n| ledger | prompts/ledger | Core cap table |\n| trust | prompts/trust | Approvals and audit |\n";
    let plan = "# Equity Ledger: plan\n\n## Runs\n| Run | Part | Slice | Stories | Needs |\n|---|---|---|---|---|\n| trust-1 | trust | 1 | T01 | plan PR |\n| ledger-1 | ledger | 1 | L01 | trust-1 |\n";
    let unit = r#"{"id":"ledger","name":"Ledger unit","when":["src/ledger/**"],"run":"true"},{"id":"trust","name":"Trust unit","when":["src/trust/**"],"run":"true"}"#;
    let cfg = format!(r#"{{"verify":{{"test":"true","paths":[{unit}]}}}}"#);
    let (_t, root) = repo(&[
        ("product/map.md", map),
        ("product/plan.md", plan),
        ("src/ledger/cap.sh", "echo 1\n"),
        ("src/trust/audit.sh", "echo 1\n"),
        ("pdd.json", cfg.as_str()),
    ]);
    git(&root, &["checkout", "-q", "-b", "feat-ledger"]);
    put(&root, "src/ledger/cap.sh", "echo 2\n");
    let (code, r) = prove(&root, Run::default());
    assert_eq!(code, 3, "{r}");
    let guard = reasons(&r)
        .into_iter()
        .find(|x| x.contains("[multi-part-integration-missing]"))
        .unwrap_or_else(|| panic!("{r}"));
    assert!(
        guard.contains("product/plan.md")
            && guard.contains("Fix:")
            && guard.contains("Rerun: `pdd prove`"),
        "{guard}"
    );

    git(&root, &["checkout", "-q", "-f", "main"]);
    let covered = format!(
        r#"{{"verify":{{"test":"true","paths":[{unit},{{"id":"cross-part","scope":"integration","name":"Unmocked flow","when":["src/ledger/**","src/trust/**","product/plan.md"],"run":"true"}}]}}}}"#
    );
    put(&root, "pdd.json", &covered);
    commit(&root, "add integration recipe");
    git(&root, &["checkout", "-q", "-b", "feat-ledger-2"]);
    put(&root, "src/ledger/cap.sh", "echo 3\n");
    let (code, r) = prove(&root, Run::default());
    assert_eq!((code, &r["notProvedReasons"]), (0, &json!([])), "{r}");

    let (_t, solo) = repo(&[
        ("product/plan.md", "# Solo: plan\n\n## Runs\n| Run | Part | Slice | Stories | Needs |\n|---|---|---|---|---|\n| ledger-1 | ledger | 1 | L01 | plan PR |\n"),
        ("src/ledger/cap.sh", "echo 1\n"),
        ("pdd.json", r#"{"verify":{"test":"true","paths":[{"id":"ledger","when":["src/ledger/**"],"run":"true"}]}}"#),
    ]);
    git(&solo, &["checkout", "-q", "-b", "solo-change"]);
    put(&solo, "src/ledger/cap.sh", "echo 2\n");
    assert_eq!(prove(&solo, Run::default()).0, 0);

    // Bullet ## Parts, Consumer/Provider/Interface and Service columns still count as parts.
    let map_bullets = "# ShopFlow: map\n\n## Parts\n- **pricing** (`src/pricing`): Pricing service.\n- **checkout** (`src/checkout`): Checkout service.\n";
    let plan_aliases = "# ShopFlow: plan\n\n## Boundaries\n| Consumer | Provider | Interface | Contract |\n|---|---|---|---|\n| checkout | pricing | pricing/pricing.quote | contracts/pricing.md |\n\n## Runs\n| Run | Service | Slice | Stories | Needs |\n|---|---|---|---|---|\n| run-pricing | pricing | 1 | S1 | - |\n| run-checkout | checkout | 1 | S2 | run-pricing |\n";
    let core_cfg =
        r#"{"verify":{"test":"true","paths":[{"id":"core","when":["src/**"],"run":"true"}]}}"#;
    let (_t, shop) = repo(&[
        ("pdd.json", core_cfg),
        ("contracts/pricing.md", "# Pricing contract\n"),
        ("product/map.md", map_bullets),
        ("product/plan.md", plan_aliases),
        (
            "prompts/pricing.prompt.md",
            "# Pricing\n\nOwn `src/pricing/service.mjs`.\n\n## Dependencies\nNone.\n",
        ),
        (
            "prompts/checkout.prompt.md",
            "# Checkout\n\nOwn `src/checkout/service.mjs`.\n\n## Dependencies\nNone.\n",
        ),
        (
            "src/pricing/service.mjs",
            "// Prompt: prompts/pricing.prompt.md\nexport const quote = () => 1;\n",
        ),
        (
            "src/checkout/service.mjs",
            "// Prompt: prompts/checkout.prompt.md\nexport const placeOrder = () => 1;\n",
        ),
    ]);
    git(&shop, &["checkout", "-q", "-b", "silo"]);
    put(
        &shop,
        "src/checkout/service.mjs",
        "// Prompt: prompts/checkout.prompt.md\nexport const placeOrder = () => 2;\n",
    );
    let shop_cfg = parse_verify_config(
        Some(&serde_json::from_str::<Value>(core_cfg).unwrap()),
        "pdd.json",
    );
    let g = inspect_multi_part_integration_guard(&shop, &shop_cfg, None, None);
    assert!(g.applicable() && !g.covered());
    assert_eq!(g.parts(), &["checkout", "pricing"]);
    assert!(g
        .reason()
        .unwrap_or("")
        .contains("[multi-part-integration-missing]"));
    let (code, r) = prove(
        &shop,
        Run {
            base: Some("main"),
            ..Run::default()
        },
    );
    assert_eq!(code, 3, "{r}");
    assert!(has_reason(&r, "[multi-part-integration-missing]"), "{r}");
    // The unwired boundary is reported (as a lint warning in Rust; JS also listed it as a
    // Not proved reason).
    assert!(
        strings(&r["lint"]["warnings"])
            .iter()
            .any(|w| w.contains("[product-boundary-unwired]")),
        "{r}"
    );

    // A multi-part plan that cannot be parsed fails closed.
    put(&shop, "product/map.md", "# ShopFlow: map\n\nProse only.\n");
    put(&shop, "product/plan.md", "# ShopFlow: plan\n\n## Boundaries\n| Alpha | Beta | Gamma |\n|---|---|---|\n| a | b | c |\n");
    let empty_cfg = parse_verify_config(Some(&json!({"verify": {"paths": []}})), "pdd.json");
    let g = inspect_multi_part_integration_guard(&shop, &empty_cfg, None, None);
    assert!(g.applicable() && !g.covered());
    assert!(
        g.reason()
            .unwrap_or("")
            .contains("[multi-part-plan-unparseable]"),
        "{:?}",
        g.reason()
    );
}

// redteam Attack 3: a touched Story with an unbound criterion blocks prove until it is bound.
#[test]
fn touched_story_with_unbound_criteria_blocks_prove() {
    let (_t, root) = repo(&[
        ("pdd.json", r#"{"verify":{"test":"true","paths":[{"id":"core","when":["src/**"],"run":"true"}]}}"#),
        (
            "prompts/helpers.prompt.md",
            "# Helpers\n\nOwn `src/helpers.mjs`.\n\n## Public operations\n- `clamp(value, min, max)`: clamps value inclusively.\n\n## Dependencies\nNone.\n",
        ),
        ("src/helpers.mjs", "// Prompt: prompts/helpers.prompt.md\nexport const clamp = (v, lo, hi) => Math.min(Math.max(v, lo), hi);\n"),
    ]);
    git(&root, &["checkout", "-q", "-b", "unbound-ac"]);
    put(
        &root,
        "user_stories/clamp-zero.md",
        "# Clamp zero ceiling\n\nAs a developer, I want clamp to honor a zero upper bound and reject inverted limits.\n\n## Acceptance criteria\n\n1. Clamping 5 between -10 and 0 returns 0.\n2. Clamping -15 between -10 and 0 returns -10.\n3. Clamping 5 between 10 and 0 returns an \"invalid_range\" error.\n",
    );
    let step = |id: &str, v: i64, lo: i64, hi: i64, ac: &str, check: Value| json!({"id": id, "op": "clamp", "input": {"value": v, "min": lo, "max": hi}, "checks": {ac: [check]}});
    let s1 = step("s1", 5, -10, 0, "1", json!(["result", "/value", "=", 0]));
    let s2 = step(
        "s2",
        -15,
        -10,
        0,
        "2",
        json!(["result", "/value", "=", -10]),
    );
    let scenario = |steps: Vec<Value>| {
        serde_json::to_string_pretty(
            &json!({"entry_path": "prompts/helpers.prompt.md", "steps": steps}),
        )
        .unwrap()
    };
    put(
        &root,
        "test/runtime/clamp-zero.json",
        &scenario(vec![s1.clone(), s2.clone()]),
    );
    let (code, r) = prove(
        &root,
        Run {
            base: Some("main"),
            ..Run::default()
        },
    );
    assert_eq!(code, 3, "{r}");
    assert!(has_reason(&r, "[story-unbound-criteria]"), "{r}");

    let s3 = step("s3", 5, 10, 0, "3", json!(["error", "=", "invalid_range"]));
    put(
        &root,
        "test/runtime/clamp-zero.json",
        &scenario(vec![s1, s2, s3]),
    );
    let (code, r) = prove(
        &root,
        Run {
            base: Some("main"),
            ..Run::default()
        },
    );
    assert_eq!(code, 0, "{r}");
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

// formal-verify Test A + Test B (Python): code-bound formal tests prove, spec models do not,
// and mutation control kills real bugs but not crashes.
#[test]
fn python_formal_tests_bind_to_code_and_mutation_control_kills_bugs() {
    let test_cmd = "PYTHONPATH=src .venv/bin/pytest tests/test_calc.py";
    let cfg = json!({"verify": {"test": test_cmd, "paths": [{"id": "py-calc", "when": ["src/calc.py"], "run": test_cmd}]}}).to_string();
    let (_t, root) = repo(&[
        (
            "pyproject.toml",
            "[project]\nname = \"pycalc\"\n[tool.pytest.ini_options]\ntestpaths = [\"tests\"]\n",
        ),
        ("pdd.json", cfg.as_str()),
        (".gitignore", ".venv/\n__pycache__/\n"),
        ("src/calc.py", CALC_PY),
        (
            "tests/test_calc.py",
            "from calc import add\n\ndef test_add():\n    assert add(2, 3) == 5\n",
        ),
    ]);
    put_exec(&root, ".venv/bin/pytest", PYTEST_SHIM);
    git(&root, &["checkout", "-q", "-b", "feat-py-formal"]);
    put(
        &root,
        "src/calc.py",
        &CALC_PY.replace("return a + b", "return int(a) + int(b)"),
    );
    put(
        &root,
        "tests/test_formal_calc.py",
        "import random\nfrom calc import add, clamp\n\ndef test_formal_prng_invariants():\n    rng = random.Random(2026)\n    for _ in range(200):\n        a = rng.randint(-500, 500)\n        b = rng.randint(-500, 500)\n        assert add(a, b) == add(b, a)\n        assert add(a, 0) == a\n        lo, hi = min(a, b), max(a, b)\n        c = clamp(rng.randint(-1000, 1000), lo, hi)\n        assert lo <= c <= hi\n",
    );
    commit(&root, "code-bound python formal test");
    let (code, r) = prove(
        &root,
        Run {
            base: Some("main"),
            ..Run::default()
        },
    );
    assert_eq!(code, 0, "{r}");
    let f = &r["formal"];
    assert_eq!(
        (&f["tier"], &f["satisfiesCodeVerification"]),
        (&json!("bounded"), &json!(true)),
        "{r}"
    );
    assert_eq!(
        (&f["files"][0]["runnerKind"], &f["files"][0]["passed"]),
        (&json!("pytest"), &json!(1)),
        "{r}"
    );
    assert_eq!(
        f["files"][0]["importedProductionModules"],
        json!(["src/calc.py"])
    );
    assert!(
        f["summary"]
            .as_str()
            .unwrap_or("")
            .contains("Formal: bounded (1 passed, code-bound)"),
        "{r}"
    );

    // Mutation control: a 1-line bug is killed; syntax and import crashes are not kills;
    // directory and symlinked targets are refused; the caller checkout is never changed.
    let env = host_env(&[]);
    let before = fs::read_to_string(root.join("src/calc.py")).unwrap();
    let formal = s(&["tests/test_formal_calc.py"]);
    let mutate = |target: &str, content: &str| {
        verify_formal_mutation_control(&root, target, content, &formal, None, 60_000, &env)
    };
    let killed = mutate(
        "src/calc.py",
        &CALC_PY.replace("return a + b", "return int(a) - int(b)"),
    );
    assert!(
        killed.executed && killed.failed_on_mutation && !killed.syntax_only_crash,
        "{}",
        killed.summary
    );
    for crash in [
        "def add(a, b:\n",
        "from does_not_exist_xyz import nope\ndef add(a, b):\n    return nope\n",
    ] {
        let m = mutate("src/calc.py", crash);
        assert!(
            !m.failed_on_mutation && m.syntax_only_crash,
            "{crash}: {}",
            m.summary
        );
    }
    assert_eq!(
        fs::read_to_string(root.join("src/calc.py")).unwrap(),
        before
    );
    assert!(!mutate("src", "x").executed);
    let outside = tempfile::tempdir().unwrap();
    put(outside.path(), "secret.py", "S = 1\n");
    symlink(outside.path().join("secret.py"), root.join("src/evil.py")).unwrap();
    let sym = mutate("src/evil.py", "x");
    assert!(
        !sym.executed && sym.summary.to_lowercase().contains("symlink"),
        "{}",
        sym.summary
    );
    fs::remove_file(root.join("src/evil.py")).unwrap();

    // A formal file that only names the module in a docstring or comment is a spec model.
    put(
        &root,
        "tests/test_formal_fake.py",
        "\"\"\"from calc import add\"\"\"\n# from calc import clamp\ndef test_standalone_tautology():\n    for x in range(50):\n        assert x + 1 > x\n",
    );
    let (code, r) = prove(
        &root,
        Run {
            base: Some("main"),
            ..Run::default()
        },
    );
    assert_eq!(code, 3, "{r}");
    assert_eq!(
        (
            &r["formal"]["tier"],
            &r["formal"]["satisfiesCodeVerification"]
        ),
        (&json!("proved_spec_model"), &json!(false)),
        "{r}"
    );
    assert!(has_reason(&r, "formal-spec-model-only"), "{r}");
    fs::remove_file(root.join("tests/test_formal_fake.py")).unwrap();

    // Editing only production code auto-links the formal test, which catches the bug.
    git(&root, &["checkout", "-q", "main"]);
    git(&root, &["merge", "-q", "--ff-only", "feat-py-formal"]);
    git(&root, &["checkout", "-q", "-b", "break-clamp"]);
    put(
        &root,
        "src/calc.py",
        &CALC_PY.replace("return min(hi, max(lo, v))", "return v"),
    );
    let (code, r) = prove(
        &root,
        Run {
            base: Some("main"),
            ..Run::default()
        },
    );
    assert_eq!(code, 1, "{r}");
    assert_eq!(
        (&r["formal"]["state"], &r["formal"]["files"][0]["file"]),
        (&json!("failed"), &json!("tests/test_formal_calc.py")),
        "{r}"
    );
}

// formal-verify Test C: docs-only PRs are not-applicable; Story rules without formal files are advisory.
#[test]
fn formal_is_not_applicable_for_docs_and_advisory_for_unchecked_rules() {
    let (_t, root) = repo(&[
        ("pdd.json", r#"{"verify":{"test":"true","paths":[]}}"#),
        ("docs/guide.md", "# Guide\n\nWelcome.\n"),
    ]);
    git(&root, &["checkout", "-q", "-b", "docs-update"]);
    put(&root, "docs/guide.md", "# Guide\n\nUpdated copy.\n");
    commit(&root, "docs");
    let (code, r) = prove(
        &root,
        Run {
            base: Some("main"),
            ..Run::default()
        },
    );
    assert_eq!(code, 0, "{r}");
    let f = &r["formal"];
    assert_eq!(
        (&f["applicable"], &f["state"], &f["summary"]),
        (
            &json!(false),
            &json!("not-applicable"),
            &json!("Formal: not-applicable")
        )
    );

    put(
        &root,
        "user_stories/ledger.md",
        "# Ledger\n\n## Rules to check\n- Balance never drops below zero.\n\n## Acceptance criteria\n1. Reject negative balance.\n",
    );
    let touched = s(&["user_stories/ledger.md"]);
    let scope = discover_formal_scope(&root, &touched, None, None);
    assert!(scope.applicable);
    assert_eq!(scope.invariant_rules.len(), 1);
    let env = host_env(&[]);
    let res = run_formal_verification(&FormalVerificationRequest {
        root: &root,
        touched_files: &touched,
        all_files: None,
        base_verify: None,
        claimed_tier: None,
        mutation_control: None,
        target_modules: None,
        timeout_ms: 30_000,
        env: &env,
    });
    assert!(res.ok);
    assert_eq!(res.state, "missing");
    assert!(
        res.summary
            .contains("Formal: missing (advisory: 1 invariant rule"),
        "{}",
        res.summary
    );
}

// formal-verify polyglot + P0-5: static code binding for Go/Rust and spoof refusal.
#[test]
fn formal_static_binding_for_go_rust_and_spoofs() {
    let (_t, root) = repo(&[
        ("go.mod", "module example.com/mathx\n\ngo 1.22\n"),
        ("pkg/mathx/add.go", "package mathx\n\nfunc Add(a, b int) int { return a + b }\n"),
        ("pkg/mathx/add_formal_test.go", "package mathx\n\nimport \"testing\"\n\nfunc TestFormalAdd(t *testing.T) {\n\tfor i := 0; i < 50; i++ {\n\t\tif Add(i, 1) != Add(1, i) { t.Fatal(\"bad\") }\n\t}\n}\n"),
        ("pkg/specx/prod.go", "package specx\n\nvar i int\nfunc Mul(a, b int) int { return a * b }\n"),
        ("pkg/specx/fake_formal_test.go", "package specx\n\nimport \"testing\"\n\n// Mul(1, 2)\nfunc TestFake(t *testing.T) {\n\tfor i := 0; i < 50; i++ {\n\t\tif i+1 <= i { t.Fatal(\"bad\") }\n\t}\n}\n"),
        ("pkg/specx/spoof_formal_test.go", "package specx\n\nimport \"testing\"\n\nconst raw = `\nimport \"example.com/mathx/pkg/specx\"\n`\n\nfunc TestSpoof(t *testing.T) {\n\tfor i := 0; i < 10; i++ { _ = i }\n}\n"),
        ("Cargo.toml", "[package]\nname = \"my-ledger\"\nversion = \"0.1.0\"\n"),
        ("src/lib.rs", "pub fn add(a: i32, b: i32) -> i32 { a + b }\n"),
        ("tests/formal_ledger.rs", "use my_ledger::add;\n#[test]\nfn formal_add() { assert_eq!(add(1, 2), 3); }\n"),
        ("tests/formal_fake.rs", "// use my_ledger::add;\n#[test]\nfn fake() { assert!(2 > 1); }\n"),
        ("tests/formal_rs_spoof.rs", "const S: &str = \"\nuse my_ledger::add;\n\";\nfn f<'a, 'b>(x: &'a str, _y: &'b str) -> &'a str {\n    // use my_ledger::add;\n    x\n}\n"),
        ("src/ledger.mjs", "export const credit = x => x + 1;\n"),
        ("src/ledger.ts", "export interface Account { balance: number }\nexport const credit = (x: number) => x + 1;\n"),
        ("src/calc.py", "def add(a, b):\n    return a + b\n"),
        ("test/js-str.formal.test.mjs", "const a = \"require('../src/ledger.mjs')\";\nconst b = \"import('../src/ledger.mjs')\";\nconst c = `\nimport { credit } from '../src/ledger.mjs';\n`;\nconst solver = \"crosshair\";\n"),
        ("test/ts-type.formal.test.ts", "import type { Account } from '../src/ledger.ts';\nconst x: Account = { balance: 1 };\nexport { x };\n"),
        ("tests/test_formal_py_spoof.py", "x = \"importlib.import_module('calc')\"\ns = \"line1 \\\nfrom calc import add\"\n"),
    ]);
    let bind = |f: &str| inspect_formal_file_binding(&root, f, &[], None);
    for (file, module) in [
        ("pkg/mathx/add_formal_test.go", "pkg/mathx/add.go"),
        ("tests/formal_ledger.rs", "src/lib.rs"),
    ] {
        let b = bind(file);
        assert!(b.code_bound, "{file}: {}", b.reason);
        assert_eq!(b.imported_production_modules, s(&[module]));
    }
    for file in ["pkg/specx/fake_formal_test.go", "tests/formal_fake.rs"] {
        let b = bind(file);
        assert_eq!(
            (b.code_bound, b.tier.as_str()),
            (false, "proved_spec_model"),
            "{file}"
        );
    }
    for file in [
        "test/js-str.formal.test.mjs",
        "test/ts-type.formal.test.ts",
        "tests/test_formal_py_spoof.py",
        "pkg/specx/spoof_formal_test.go",
        "tests/formal_rs_spoof.rs",
    ] {
        assert!(
            !bind(file).code_bound,
            "{file} must not satisfy code binding"
        );
    }
    assert!(
        !bind("test/js-str.formal.test.mjs").has_code_bound_solver,
        "a \"crosshair\" string is not solver evidence"
    );

    // A symlinked formal file is never code-bound.
    let outside = tempfile::tempdir().unwrap();
    put(outside.path(), "secret.mjs", "export const s = 1;\n");
    symlink(
        outside.path().join("secret.mjs"),
        root.join("test/evil.formal.test.mjs"),
    )
    .unwrap();
    assert!(!bind("test/evil.formal.test.mjs").code_bound);
}

// formal-verify P0-4/P1-7: runner argument injection and report parsing edge cases.
#[test]
fn runner_invocations_neutralize_dash_operands_and_parsers_handle_headers() {
    let py = build_runner_invocation(
        "pytest",
        None,
        &s(&["-o=addopts=evil_formal_test.py"]),
        Some("/tmp/j.xml"),
        None,
    );
    let n = py.args.len();
    assert_eq!(
        (&py.args[n - 2][..], &py.args[n - 1][..]),
        ("--", "./-o=addopts=evil_formal_test.py")
    );
    let vit = build_runner_invocation(
        "vitest",
        None,
        &s(&["--config=evil.formal.test.ts"]),
        Some("/tmp/v.xml"),
        None,
    );
    let n = vit.args.len();
    assert_eq!(vit.args[0], "--no-install");
    assert_eq!(
        (&vit.args[n - 2][..], &vit.args[n - 1][..]),
        ("--", "./--config=evil.formal.test.ts")
    );
    let node = build_runner_invocation(
        "node:test",
        None,
        &s(&["--import=evil.formal.test.mjs"]),
        None,
        None,
    );
    assert_eq!(
        &node.args[..3],
        [
            "--test-reporter=tap",
            "--",
            "./--import=evil.formal.test.mjs"
        ]
    );

    let param = parse_pytest_verbose_report(
        "tests/test_a.py::test_fn[hello world] PASSED [100%]\n====== 1 passed in 0.02s ======\n",
    );
    assert!(param.ok);
    assert_eq!(param.cases.len(), 1);
    assert_eq!(param.cases[0].id, "tests/test_a.py::test_fn[hello world]");
    let vit = parse_vitest_verbose_report(" ✓ test/a.test.ts (1 test) 4ms\n   ✓ adds numbers 2ms\n\n Test Files  1 passed (1)\n      Tests  1 passed (1)\n   Duration  12ms\n");
    assert!(vit.ok);
    assert_eq!(
        vit.cases.len(),
        1,
        "the file header line is not a test case"
    );
    assert_eq!(vit.cases[0].id, "adds numbers");
}

// prove.test.mjs REG-002 + #3723 + live-repo polish #1: repo test command detection.
#[test]
fn detect_repo_test_command_covers_lockfiles_python_ruby_and_build_tools() {
    let env = BTreeMap::new();
    let none = |_: &str| false;
    let detect = |files: &[(&str, &str)], probe: &dyn Fn(&str) -> bool| {
        let tmp = tempfile::tempdir().unwrap();
        for (rel, content) in files {
            if rel.ends_with('/') {
                fs::create_dir_all(tmp.path().join(rel)).unwrap();
            } else {
                put(tmp.path(), rel, content);
            }
        }
        detect_repo_test_command_with_probe(tmp.path(), &env, Some(probe))
    };
    let pkg = (
        "package.json",
        r#"{"name":"demo","scripts":{"test":"node --test"}}"#,
    );
    let pyproject = ("pyproject.toml", "[project]\nname = \"demo\"\n");
    type Case<'a> = (
        Vec<(&'a str, &'a str)>,
        &'a dyn Fn(&str) -> bool,
        Option<&'a str>,
    );
    let cases: Vec<Case> = vec![
        (vec![pkg, ("pnpm-lock.yaml", "")], &none, Some("pnpm test")),
        (vec![pkg, ("yarn.lock", "")], &none, Some("yarn test")),
        (vec![pkg, ("bun.lockb", "")], &none, Some("bun run test")),
        (vec![pkg], &none, Some("npm test")),
        (
            vec![("package.json", r#"{"name":"demo"}"#), ("bun.lock", "")],
            &none,
            Some("bun test"),
        ),
        (
            vec![pyproject, ("uv.lock", "version = 1\n")],
            &|b: &str| b == "uv",
            Some("uv run pytest"),
        ),
        (
            vec![pyproject, ("poetry.lock", "")],
            &|b: &str| b == "poetry",
            Some("poetry run pytest"),
        ),
        (
            vec![pyproject],
            &|b: &str| b == "pytest" || b == "python3 -m pytest",
            Some("pytest"),
        ),
        (
            vec![pyproject, ("src/pkg/", "")],
            &|b: &str| b == "pytest",
            Some("PYTHONPATH=src pytest"),
        ),
        (
            vec![("Cargo.toml", "[package]\nname = \"demo\"\n")],
            &none,
            Some("cargo test"),
        ),
        (
            vec![("run-test.rb", "puts 'ok'\n")],
            &none,
            Some("ruby run-test.rb"),
        ),
        (
            vec![("Rakefile", "task :test\n"), ("test/", "")],
            &none,
            Some("rake test"),
        ),
        (
            vec![
                ("setup.py", "from setuptools import setup\n"),
                ("src/", ""),
                ("test/", ""),
            ],
            &none,
            Some("PYTHONPATH=src python3 -m unittest discover -s test"),
        ),
        (
            vec![("gradlew", "#!/bin/sh\n")],
            &none,
            Some("./gradlew test"),
        ),
        (
            vec![("pom.xml", "<project></project>\n")],
            &none,
            Some("mvn test"),
        ),
        (
            vec![("CMakeLists.txt", "cmake_minimum_required(VERSION 3.20)\n")],
            &none,
            Some("ctest"),
        ),
        (vec![], &none, None),
    ];
    for (files, probe, want) in cases {
        assert_eq!(detect(&files, probe).as_deref(), want, "{files:?}");
    }

    // venv/bin/pytest is used when .venv is absent (both ignored).
    let (_t, root) = repo(&[
        (".gitignore", ".venv/\nvenv/\n"),
        pyproject,
        ("src/__init__.py", ""),
    ]);
    put_exec(&root, "venv/bin/pytest", "#!/bin/sh\nexit 0\n");
    assert_eq!(
        detect_repo_test_command_with_probe(&root, &env, Some(&none)).as_deref(),
        Some("PYTHONPATH=src venv/bin/pytest")
    );
}

// redteam Attack 6: YAML 1.2 zero-indent `ports:` lists are read.
#[test]
fn frontmatter_ports_accept_zero_indent_yaml_lists() {
    for text in [
        "---\nkind: native-only\nreason: OS HSM secret minting.\nports:\n- vault.mint_secret\n---\n# Vault\n",
        "---\nkind: native-only\nports:\n  - vault.mint_secret\n---\n# Vault\n",
    ] {
        let ports: Vec<String> = extract_frontmatter_ports(text).iter().map(|p| p.port().to_string()).collect();
        assert_eq!(ports, ["vault.mint_secret"], "{text}");
    }
}
