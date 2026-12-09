//! Rust ports of the user-visible `pdd prove` and formal-verification behavior that the
//! JS suites `test/core/prove.test.mjs`, `test/core/formal-verify.test.mjs` and the prove
//! parts of `test/redteam-hardening.test.mjs` guarded. Test commands use `sh` and `python3`
//! fakes so the tests need no Node, Go or pytest install.
//! Part 2 of the tests ported from JS; shared helpers are repeated in each part.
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
            .any(|x| (x.to_lowercase().contains("no output for")
                || x.to_lowercase()
                    .contains("no output and no cpu activity for"))
                && x.contains("paths (1/1 ok)")),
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

    // A merge-base command may run, but a side effect alone cannot verify code.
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
    assert_eq!(code, 3, "{r}");
    assert!(root.join(".trusted-formal-ran").exists());
    assert_eq!(r["formal"]["tier"], json!("proved_spec_model"));
    assert!(has_reason(&r, "verify.formal_command"));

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
    let g = inspect_multi_part_integration_guard(&shop, &shop_cfg, None, None, None);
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
    let g = inspect_multi_part_integration_guard(&shop, &empty_cfg, None, None, None);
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
