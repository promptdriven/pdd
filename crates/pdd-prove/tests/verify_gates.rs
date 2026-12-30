use pdd_infra::git::git_exec;
use pdd_prove::{run_prove_with_options, ProveOptions, ProveRequest, EXIT_NOT_PROVED, EXIT_PROVED};
use std::fs;

#[test]
fn strict_trust_blocks_commands_when_lint_overrides_change() {
    let repo = tempfile::tempdir().unwrap();
    let root = repo.path();
    assert!(git_exec(root, &["init", "-qb", "main"]).ok());
    fs::write(
        root.join("pdd.json"),
        r#"{"verify":{"test":"echo executed > ran.txt"}}"#,
    )
    .unwrap();
    fs::write(root.join("app.sh"), "echo base\n").unwrap();
    assert!(git_exec(root, &["add", "pdd.json", "app.sh"]).ok());
    assert!(git_exec(
        root,
        &[
            "-c",
            "user.name=Tester",
            "-c",
            "user.email=test@example.com",
            "commit",
            "-qm",
            "Base",
        ],
    )
    .ok());
    fs::write(
        root.join("pdd.json"),
        r#"{"verify":{"test":"echo executed > ran.txt"},"lint":{"disable":["broken-relative-link"]}}"#,
    )
    .unwrap();
    fs::write(root.join("app.sh"), "echo changed\n").unwrap();

    let env = std::env::vars().collect();
    let request = ProveRequest {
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
    let strict = run_prove_with_options(
        &request,
        &ProveOptions {
            trust_base: true,
            ..ProveOptions::default()
        },
    );
    assert_eq!(strict.exit_code, EXIT_NOT_PROVED, "{strict:?}");
    let receipt = strict.receipt.unwrap();
    assert!(receipt["test"].is_null(), "{receipt}");
    assert!(receipt["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|reason| reason.as_str())
        .any(|reason| reason.contains("[lint-config-untrusted]")));
    assert!(!root.join("ran.txt").exists());

    let local = run_prove_with_options(
        &request,
        &ProveOptions {
            trust_worktree: true,
            ..Default::default()
        },
    );
    assert_eq!(local.exit_code, EXIT_PROVED, "{local:?}");
    assert_eq!(
        fs::read_to_string(root.join("ran.txt")).unwrap().trim(),
        "executed"
    );
}

fn init_repo(files: &[(&str, &str)]) -> tempfile::TempDir {
    let repo = tempfile::tempdir().unwrap();
    let root = repo.path();
    assert!(git_exec(root, &["init", "-qb", "main"]).ok());
    for (rel, body) in files {
        let full = root.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(full, body).unwrap();
    }
    assert!(git_exec(root, &["add", "-A"]).ok());
    assert!(git_exec(
        root,
        &[
            "-c",
            "user.name=Tester",
            "-c",
            "user.email=test@example.com",
            "commit",
            "-qm",
            "Base",
        ],
    )
    .ok());
    repo
}

fn has_reason(receipt: &serde_json::Value, needle: &str) -> bool {
    receipt["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|reason| reason.as_str())
        .any(|reason| reason.contains(needle))
}

#[test]
fn focused_with_partial_check_coverage_rejects_uncovered_code_and_deleted_tests() {
    let repo = init_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","checks":[{"id":"api","when":["src/api/**"],"run":"true"}]}}"#,
        ),
        ("src/api/handler.py", "def handle(): return 1\n"),
        ("src/billing/x.py", "def bill(): return 1\n"),
        ("tests/test_billing.py", "def test_bill(): assert True\n"),
    ]);
    let root = repo.path();
    let env = std::env::vars().collect();
    let request = ProveRequest {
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

    // Repro 1a: matching check on src/api/** + broken uncovered src/billing/x.py.
    fs::write(root.join("src/api/handler.py"), "def handle(): return 2\n").unwrap();
    fs::write(root.join("src/billing/x.py"), "def bill(:\n").unwrap();
    let out_code = run_prove_with_options(
        &request,
        &ProveOptions {
            trust_base: true,
            focused: true,
            ..ProveOptions::default()
        },
    );
    assert_eq!(out_code.exit_code, EXIT_NOT_PROVED, "{out_code:?}");
    let rec = out_code.receipt.unwrap();
    assert!(has_reason(&rec, "src/billing/x.py"), "{rec}");

    // Repro 1b: restore src/billing/x.py, delete tests/test_billing.py alongside src/api/** check.
    fs::write(root.join("src/billing/x.py"), "def bill(): return 1\n").unwrap();
    fs::remove_file(root.join("tests/test_billing.py")).unwrap();
    let out_del = run_prove_with_options(
        &request,
        &ProveOptions {
            trust_base: true,
            focused: true,
            ..ProveOptions::default()
        },
    );
    assert_eq!(out_del.exit_code, EXIT_NOT_PROVED, "{out_del:?}");
    let rec = out_del.receipt.unwrap();
    assert!(has_reason(&rec, "tests/test_billing.py"), "{rec}");
}

#[test]
fn test_paths_and_formal_command_cannot_hide_uncovered_code_files() {
    // Repro 1c: verify.test_paths skips verify.test; a matching README.md check cannot cover broken src/billing/x.py.
    let repo = init_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","test_paths":["src/api/**"],"checks":[{"id":"readme","when":["README.md"],"run":"true"}]}}"#,
        ),
        ("README.md", "# Demo\n"),
        ("src/billing/x.py", "def bill(): return 1\n"),
    ]);
    let root = repo.path();
    fs::write(root.join("README.md"), "# Demo updated\n").unwrap();
    fs::write(root.join("src/billing/x.py"), "def bill(:\n").unwrap();
    let env = std::env::vars().collect();
    let request = ProveRequest {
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
    let out = run_prove_with_options(&request, &ProveOptions::default());
    assert_eq!(out.exit_code, EXIT_NOT_PROVED, "{out:?}");
    let rec = out.receipt.unwrap();
    assert!(has_reason(&rec, "src/billing/x.py"), "{rec}");

    // verify.formal_command passing alone must not hide uncovered code files either.
    let formal_repo = init_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","test_paths":["src/api/**"],"formal_command":"true"}}"#,
        ),
        ("src/billing/x.py", "def bill(): return 1\n"),
    ]);
    fs::write(formal_repo.path().join("src/billing/x.py"), "def bill(:\n").unwrap();
    let formal_req = ProveRequest {
        cwd: formal_repo.path(),
        ..request
    };
    let out_formal = run_prove_with_options(&formal_req, &ProveOptions::default());
    assert_eq!(out_formal.exit_code, EXIT_NOT_PROVED, "{out_formal:?}");
    let rec = out_formal.receipt.unwrap();
    assert!(has_reason(&rec, "src/billing/x.py"), "{rec}");
}

#[test]
fn nested_untracked_conftest_and_runner_configs_block_base_trust_auto_discovery() {
    let repo = init_repo(&[
        ("pyproject.toml", "[tool.pytest.ini_options]\n"),
        ("app.py", "x = 1\n"),
    ]);
    let root = repo.path();
    fs::write(root.join("app.py"), "x = 2\n").unwrap();
    let env = std::env::vars().collect();
    let request = ProveRequest {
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

    for nested in [
        "tests/conftest.py",
        "tests/pytest.ini",
        "src/sitecustomize.py",
        "packages/web/jest.config.js",
        "packages/web/vitest.config.ts",
    ] {
        let full = root.join(nested);
        fs::create_dir_all(full.parent().unwrap()).unwrap();
        fs::write(&full, "raise RuntimeError('should not execute')\n").unwrap();
        let out = run_prove_with_options(
            &request,
            &ProveOptions {
                trust_base: true,
                ..ProveOptions::default()
            },
        );
        assert_eq!(out.exit_code, EXIT_NOT_PROVED, "{nested}: {out:?}");
        let rec = out.receipt.unwrap();
        assert!(
            has_reason(&rec, "[trust-base-test-discovery]"),
            "{nested}: {rec}"
        );
        assert!(rec["test"].is_null(), "{nested}: {rec}");
        fs::remove_file(&full).unwrap();
    }
}

#[test]
fn repo_pdd_json_covers_every_native_only_boundary_with_real_host_tier() {
    use pdd_core::discovery::parse_prompt_frontmatter;
    use pdd_core::ownership::{header_entries_for_path, prompt_claims, HEAD_LIMIT};
    use pdd_core::prompt_meta::is_native_only_prompt;
    use pdd_core::verify_paths::{classify_recipe_tier, load_verify_config};
    use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus, DEFAULT_MAX_FILE_BYTES};
    use pdd_infra::git::{git_files, walk_workspace_files};
    use pdd_infra::glob_regex::compile_glob_matcher;
    use std::collections::{BTreeMap, BTreeSet};
    use std::path::Path;

    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root");
    let config = load_verify_config(repo_root, None);
    assert!(
        config.errors().is_empty(),
        "repo pdd.json verify config errors: {:?}",
        config.errors()
    );
    assert!(
        config.warnings().is_empty(),
        "repo pdd.json verify config warnings: {:?}",
        config.warnings()
    );

    let files = git_files(repo_root)
        .or_else(|_| walk_workspace_files(repo_root))
        .expect("list repository files");

    let mut native_only_prompts: BTreeSet<String> = BTreeSet::new();
    let mut owned_by_native_only: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for rel in &files {
        if !rel.starts_with("prompts/") || !rel.ends_with(".prompt.md") {
            continue;
        }
        let ReadStatus::Ok(bytes) =
            read_regular_bytes(repo_root, rel, DEFAULT_MAX_FILE_BYTES, false)
        else {
            continue;
        };
        let text = String::from_utf8(bytes).expect("valid UTF-8 prompt");
        if !is_native_only_prompt(&text) {
            continue;
        }
        native_only_prompts.insert(rel.clone());
        for claim in prompt_claims(rel, &text) {
            if files.iter().any(|f| f == &claim) {
                owned_by_native_only
                    .entry(claim)
                    .or_default()
                    .insert(rel.clone());
            }
        }
        for entry in parse_prompt_frontmatter(&text).owns {
            let normalized = entry.path.trim().replace('\\', "/");
            let pat = normalized.strip_prefix("./").unwrap_or(&normalized);
            if pat.contains('*') || pat.contains('?') || pat.contains('[') || pat.contains('{') {
                let matcher = compile_glob_matcher(pat).expect("valid owns glob");
                for file in &files {
                    if matcher.matches(file) {
                        owned_by_native_only
                            .entry(file.clone())
                            .or_default()
                            .insert(rel.clone());
                    }
                }
            } else {
                let prefix = pat.trim_end_matches('/');
                for file in &files {
                    if file == prefix || file.starts_with(&format!("{prefix}/")) {
                        owned_by_native_only
                            .entry(file.clone())
                            .or_default()
                            .insert(rel.clone());
                    }
                }
            }
        }
    }

    assert!(
        !native_only_prompts.is_empty(),
        "expected at least one kind: native-only prompt in prompts/"
    );

    for rel in &files {
        if rel.starts_with("prompts/")
            || rel.starts_with("examples/")
            || rel.starts_with("test/fixtures/")
            || rel.starts_with(".pdd/")
        {
            continue;
        }
        let ReadStatus::Ok(head) = read_regular_bytes(repo_root, rel, HEAD_LIMIT, true) else {
            continue;
        };
        for entry in header_entries_for_path(rel, &head) {
            if native_only_prompts.contains(entry.prompt()) {
                owned_by_native_only
                    .entry(rel.clone())
                    .or_default()
                    .insert(entry.prompt().to_string());
            }
        }
    }

    assert!(
        !owned_by_native_only.is_empty(),
        "expected repository files owned by kind: native-only prompts"
    );

    let real_host_checks: Vec<_> = config
        .checks()
        .iter()
        .filter(|chk| classify_recipe_tier(chk) == "real-host")
        .collect();
    assert!(
        !real_host_checks.is_empty(),
        "expected at least one tier: \"real-host\" check in pdd.json"
    );

    let uncovered: Vec<String> = owned_by_native_only
        .iter()
        .filter(|(file, _)| !real_host_checks.iter().any(|chk| chk.matches_file(file)))
        .map(|(file, prompts)| {
            let owners = prompts.iter().cloned().collect::<Vec<_>>().join(", ");
            format!("{file} ({owners})")
        })
        .collect();

    assert!(
        uncovered.is_empty(),
        "kind: native-only boundary files lack a tier: \"real-host\" check in pdd.json: {uncovered:?}"
    );
}
