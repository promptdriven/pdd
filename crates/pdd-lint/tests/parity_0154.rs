use pdd_lint::rules::config::{
    load_project_lint_config_from_value, merge_base_trusted_policy, BaseTrustedCommands,
    BaseTrustedOverrides,
};
use pdd_lint::rules::scenario_hygiene::{
    evaluate_scenario_hygiene, ScenarioHygieneConfig, DEFAULT_SCENARIO_MAX_STEPS,
};
use pdd_lint::rules::upstream_linters::{
    detect_upstream_linters, format_upstream_linter_report, run_upstream_linters,
};
use pdd_lint::rules::{lint_repo_project, ProjectLintRequest};
use pdd_lint::runner::{run_local_lint_buffered, LocalLintRequest};
use pdd_lint::vector_export::{
    export_formal_vectors, normalize_itf_value, run_vector_export_with_io, VectorExportOptions,
    VectorExportRequest, FORMAL_VECTORS_SCHEMA,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::PermissionsExt;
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

#[test]
fn scenario_hygiene_warns_oversized_and_respects_config_and_base_trust() {
    let steps: Vec<Value> = (1..=16)
        .map(|i| {
            json!({
                "id": format!("s{i}"),
                "op": "ping",
                "input": {},
                "checks": {"1": [["result", "/ok", "=", true]]}
            })
        })
        .collect();
    let doc = json!({
        "entry_path": "prompts/app.prompt.md",
        "steps": steps
    });
    let eval = evaluate_scenario_hygiene(&doc, "tests/big.json", ScenarioHygieneConfig::default());
    assert!(eval.is_oversized());
    let finding = eval.finding().expect("finding");
    assert_eq!(finding.code(), "scenario-oversized");
    assert_eq!(finding.default_severity(), "warn");
    assert_eq!(finding.rerun(), Some("pdd lint"));

    // Raising max_steps to 20 silences it
    let relaxed = evaluate_scenario_hygiene(
        &doc,
        "tests/big.json",
        ScenarioHygieneConfig::new(Some(20), None),
    );
    assert!(!relaxed.is_oversized());

    // Config validation & merge-base clamping
    let wt_cfg = load_project_lint_config_from_value(&json!({
        "lint": {
            "scenario": { "max_steps": 50, "max_world_bytes": 65536 }
        }
    }));
    assert!(wt_cfg.config_errors().is_empty());
    assert_eq!(wt_cfg.scenario_config().max_steps(), Some(50));
    let merged = merge_base_trusted_policy(
        &wt_cfg,
        &BaseTrustedOverrides::default(),
        &BaseTrustedCommands::default(),
    );
    assert_eq!(
        merged.scenario_config.effective_max_steps(),
        DEFAULT_SCENARIO_MAX_STEPS
    );
    assert!(merged
        .untrusted_overrides
        .contains(&"lint.scenario.max_steps".to_string()));
    assert!(merged
        .untrusted_overrides
        .contains(&"lint.scenario.max_world_bytes".to_string()));
}

#[test]
fn upstream_linters_detect_run_and_format() {
    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path();
    let bin_dir = root.join("mock_bin");
    fs::create_dir_all(&bin_dir).unwrap();
    fs::write(root.join("pyproject.toml"), "[project]\nname = \"demo\"\n").unwrap();
    fs::write(root.join("package.json"), r#"{"name":"demo"}"#).unwrap();

    // Mock ruff binary that succeeds on --version and fails on `check .`
    let ruff_bin = bin_dir.join("ruff");
    fs::write(
        &ruff_bin,
        "#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then echo \"ruff 0.9.0\"; exit 0; fi\necho \"E501 line too long\"\nexit 1\n",
    )
    .unwrap();
    fs::set_permissions(&ruff_bin, fs::Permissions::from_mode(0o755)).unwrap();

    let mut env = BTreeMap::new();
    env.insert("PATH".to_string(), bin_dir.to_string_lossy().into_owned());

    let specs = detect_upstream_linters(root, &env);
    assert_eq!(specs.len(), 2);
    assert_eq!(specs[0].tool(), "ruff");
    assert_eq!(specs[1].tool(), "oxlint");
    assert!(!specs[1].is_configured());

    let run = run_upstream_linters(root, &env, 10_000);
    assert!(!run.ok());
    assert_eq!(run.results().len(), 2);
    assert_eq!(run.results()[0].status(), "failed");
    assert_eq!(run.results()[0].version(), Some("ruff 0.9.0"));
    assert_eq!(run.results()[1].status(), "unconfigured");
    assert_eq!(run.errors().len(), 1);
    assert!(run.errors()[0].contains("[upstream-linter-failed:ruff]"));

    let report = format_upstream_linter_report(run.results());
    assert!(report.contains("Upstream linter [pyproject.toml]: ruff (ruff 0.9.0) — exit 1"));
    assert!(report
        .contains("Upstream linter [package.json]: oxlint — not run: no JS/TS linter configured"));
}

#[test]
fn vector_export_converts_formal_spec_itf_traces_splits_and_guards_writes() {
    // 1. Quint ITF value normalization (#bigint, #tup, #set, #map)
    let normalized = normalize_itf_value(&json!({
        "n": { "#bigint": "9007199254740993" },
        "huge": { "#bigint": "123456789012345678901234567890" },
        "pair": { "#tup": [1, 2] },
        "items": { "#set": ["a", "b"] },
        "kv": { "#map": [["k1", { "#bigint": "42" }]] },
        "#meta": { "index": 0 }
    }));
    assert_eq!(normalized["n"], json!(9007199254740993i64));
    assert_eq!(normalized["pair"], json!([1, 2]));
    assert_eq!(normalized["items"], json!(["a", "b"]));
    assert_eq!(normalized["kv"]["k1"], json!(42));
    assert!(normalized.get("#meta").is_none());

    // 2. ITF trace conversion + split export
    let itf_trace = json!({
        "#meta": { "format": "ITF" },
        "states": [
            { "#meta": { "index": 0 }, "balance": { "#bigint": "100" } },
            { "#meta": { "index": 1 }, "action": "deposit", "input": { "amount": { "#bigint": "50" } }, "balance": { "#bigint": "150" } },
            { "#meta": { "index": 2 }, "action": "withdraw", "input": { "amount": { "#bigint": "20" } }, "balance": { "#bigint": "130" } },
            { "#meta": { "index": 3 }, "action": "withdraw", "input": { "amount": { "#bigint": "999" } }, "error": "INSUFFICIENT_FUNDS", "balance": { "#bigint": "130" } }
        ]
    });
    let exported = export_formal_vectors(
        &itf_trace,
        &VectorExportOptions {
            story_path: Some("user_stories/wallet.md"),
            entry_path: Some("prompts/wallet.prompt.md"),
            default_op: None,
            default_criterion: Some("1"),
            max_steps: 2,
            split: true,
            output_base_path: "tests/wallet.formal.json",
            story_source: Some("# Wallet\n\n## Acceptance Criteria\n1. Tracks balance.\n"),
        },
    )
    .expect("export");
    assert_eq!(exported.files().len(), 2);
    assert_eq!(exported.files()[0].path(), "tests/wallet.formal-01.json");
    assert_eq!(exported.files()[0].step_count(), 2);
    assert_eq!(exported.files()[1].path(), "tests/wallet.formal-02.json");
    assert_eq!(exported.files()[1].step_count(), 1);

    // 3. Rejects patch-null-deletes-key
    let patch_null_spec = json!({
        "schema_version": FORMAL_VECTORS_SCHEMA,
        "entry_path": "prompts/app.prompt.md",
        "default_op": "update",
        "seeds": { "base": { "a": 1, "b": 2 } },
        "cases": [{
            "id": "c1",
            "from": "base",
            "patch": { "b": null },
            "expect": { "/ok": true }
        }]
    });
    let err = export_formal_vectors(&patch_null_spec, &VectorExportOptions::default())
        .expect_err("should reject patch null");
    assert_eq!(err.code(), "patch-null-deletes-key");

    // 4. End-to-end run_vector_export_with_io --write and path traversal refusal
    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path();
    git(root, &["init", "-q"]);
    let spec_json = serde_json::to_string(&json!({
        "schema_version": FORMAL_VECTORS_SCHEMA,
        "entry_path": "prompts/wallet.prompt.md",
        "default_op": "deposit",
        "cases": [{ "id": "c1", "input": {"amount": 10}, "expect": {"/balance": 10} }]
    }))
    .unwrap();

    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let rc_escape = run_vector_export_with_io(
        &VectorExportRequest {
            cwd: root,
            input_path: Some("-"),
            out_path: Some("../outside.json"),
            story_path: None,
            entry_path: None,
            op: None,
            criterion: None,
            max_steps: 15,
            split: false,
            write: true,
            json: false,
        },
        Some(&spec_json),
        &mut stdout,
        &mut stderr,
    );
    assert_eq!(rc_escape, 2);

    stdout.clear();
    stderr.clear();
    let rc_ok = run_vector_export_with_io(
        &VectorExportRequest {
            cwd: root,
            input_path: Some("-"),
            out_path: Some("tests/wallet.formal.json"),
            story_path: None,
            entry_path: None,
            op: None,
            criterion: None,
            max_steps: 15,
            split: false,
            write: true,
            json: true,
        },
        Some(&spec_json),
        &mut stdout,
        &mut stderr,
    );
    assert_eq!(rc_ok, 0, "stderr={}", String::from_utf8_lossy(&stderr));
    assert!(root.join("tests/wallet.formal.json").is_file());
    let payload: Value = serde_json::from_slice(&stdout).expect("json stdout");
    assert_eq!(payload["ok"], json!(true));
    assert_eq!(payload["written"], json!(true));
}

#[test]
fn lint_repo_project_has_no_c1_false_positive_on_rust_src_test_modules() {
    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path();
    git(root, &["init", "-q"]);
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("crates/pdd-runtime/src")).unwrap();
    fs::write(
        root.join("prompts/compiled.prompt.md"),
        "# Compiled runner\n\nOwns `crates/pdd-runtime/src/compiled_test.rs`.\n",
    )
    .unwrap();
    fs::write(
        root.join("crates/pdd-runtime/src/compiled_test.rs"),
        "// Prompt: prompts/compiled.prompt.md\npub fn run() {}\n",
    )
    .unwrap();
    git(root, &["add", "."]);
    git(root, &["commit", "-q", "-m", "init"]);

    let res = lint_repo_project(ProjectLintRequest {
        root,
        files: None,
        prompt_paths: None,
        test_paths: None,
        scope: None,
        config: None,
        workspace_policy: None,
        trust_base_ref: None,
        enforce_base_trust: false,
        require_full_story_criteria: false,
    });
    assert!(
        !res.findings()
            .iter()
            .any(|f| f.code() == "misplaced-test-prompt"),
        "unexpected misplaced-test-prompt: {:?}",
        res.findings()
    );
}

#[test]
fn scoped_local_lint_emits_single_clean_warning_for_compact_error_and_isolates_siblings() {
    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path();
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();

    fs::write(
        root.join("prompts/shared.prompt.md"),
        "# Shared\n\nReturn `{ ok: true }` from `run()`.\n\n## Dependencies\n\nNone.\n",
    )
    .unwrap();
    fs::write(
        root.join("user_stories/clean-story.md"),
        "# Clean\n\nAs a developer, I want clean checks, so that clean passes.\n\n## Acceptance criteria\n\n1. Running returns ok true.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/clean-story.json"),
        serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/shared.prompt.md",
            "steps": [{ "id": "s1", "op": "run", "input": {}, "checks": { "1": [["result", "/ok", "=", true]] } }]
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(
        root.join("user_stories/broken-story.md"),
        "# Broken\n\nAs a developer, I want errors caught, so that typos fail fast.\n\n## Acceptance criteria\n\n1. Running returns ok true.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/broken-story.json"),
        serde_json::to_string_pretty(&json!({
            "entry_paths": ["prompts/shared.prompt.md"],
            "steps": [{ "id": "s1", "op": "run", "input": {}, "checks": { "1": [["result", "/ok", "bogus_op", true]] } }]
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(
        root.join("user_stories/warn-story.md"),
        "# Warn\n\nAs a developer, I want patch-null warnings, so that null deletion is visible.\n\n## Acceptance criteria\n\n1. Running returns ok true.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/warn-story.json"),
        serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/shared.prompt.md",
            "seeds": { "base": { "note": "hi" } },
            "steps": [{ "id": "s1", "op": "run", "from": "base", "patch": { "note": null }, "checks": { "1": [["result", "/ok", "=", true]] } }]
        }))
        .unwrap(),
    )
    .unwrap();

    git(root, &["init", "-q"]);
    git(root, &["add", "-A"]);

    // 1. Clean story isolates sibling warnings/errors
    let clean_words = vec!["clean-story".to_string()];
    let mut clean_out = String::new();
    let mut clean_err = String::new();
    let clean_rc = run_local_lint_buffered(
        &LocalLintRequest {
            cwd: root,
            words: &clean_words,
            json: true,
            diff: false,
            base_ref: None,
            run_commands: false,
            trust_working_tree: false,
            include_svg: true,
            config: None,
            workspace_policy: None,
        },
        false,
        &mut clean_out,
        &mut clean_err,
    );
    assert_eq!(clean_rc, 0, "out={clean_out} err={clean_err}");
    let clean_json: Value = serde_json::from_str(&clean_out).expect("clean json");
    assert_eq!(clean_json["problems"], json!([]));
    let clean_warnings = clean_json["warnings"].as_array().expect("warnings");
    assert!(!clean_warnings
        .iter()
        .any(|w| w.as_str().unwrap_or("").contains("warn-story")
            || w.as_str().unwrap_or("").contains("broken-story")));

    // 2. Broken story surfaces promoted problem AND single clean warning without duplication
    let broken_words = vec!["broken-story".to_string()];
    let mut broken_out = String::new();
    let mut broken_err = String::new();
    let broken_rc = run_local_lint_buffered(
        &LocalLintRequest {
            cwd: root,
            words: &broken_words,
            json: true,
            diff: false,
            base_ref: None,
            run_commands: false,
            trust_working_tree: false,
            include_svg: true,
            config: None,
            workspace_policy: None,
        },
        false,
        &mut broken_out,
        &mut broken_err,
    );
    assert_eq!(broken_rc, 1, "out={broken_out} err={broken_err}");
    let broken_json: Value = serde_json::from_str(&broken_out).expect("broken json");
    let problems = broken_json["problems"].as_array().expect("problems");
    assert!(problems.iter().any(|p| {
        let s = p.as_str().unwrap_or("");
        s.contains("tests/broken-story.json")
            && s.contains("compact-scenario-compile")
            && s.contains("Fix:")
            && s.contains("Rerun: pdd lint")
    }));
    let bogus_warnings: Vec<&str> = broken_json["warnings"]
        .as_array()
        .expect("warnings")
        .iter()
        .filter_map(Value::as_str)
        .filter(|w| w.contains("bogus_op"))
        .collect();
    assert_eq!(
        bogus_warnings.len(),
        0,
        "invalid scenario operator must emit 1 error and 0 warnings (no double-counting), got: {:?}",
        bogus_warnings
    );
}
