use pdd_lint::ai_lint::{
    apply_verifier_decisions, build_ai_lint_target, collect_linked_manifest, rank_and_cap_findings,
    run_adaptive_ai_lint, select_review_checklists, verify_candidate_findings,
    AdaptiveAiLintRequest, AiLintModelRunner, AiLintTarget, VerifierDecision, MAX_AI_LINT_FINDINGS,
    REVIEW_CHECKLISTS,
};
use pdd_lint::rules::diff_spotlight::{
    analyze_diff_entries, detect_shadow_binaries, format_shadow_binary_error,
    match_shadow_bin_path, run_diff_spotlight, DiffSpotlightEntry,
};
use pdd_lint::rules::prompt_rules::{
    collect_markdown_integrity_findings, collect_operations_table_integrity_findings,
    collect_prompt_dependency_findings_with_root, collect_prompt_structure_findings,
};
use pdd_lint::rules::{lint_repo_project, ProjectLintRequest};
use pdd_lint::runner::{run_local_lint_buffered, LocalLintRequest};
use pdd_lint::story::lint_story;
use serde_json::{json, Value};
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

fn git(root: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", "Tester")
        .env("GIT_AUTHOR_EMAIL", "test@example.com")
        .env("GIT_COMMITTER_NAME", "Tester")
        .env("GIT_COMMITTER_EMAIL", "test@example.com")
        .output()
        .expect("run git");
    assert!(
        out.status.success(),
        "git {:?} failed: {}",
        args,
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn pr3752_tier0_structural_lint_deletes_legacy_heuristics_and_catches_real_defects() {
    // 1. Native-only prompt with arbitrary port names produces 0 errors (regex port lint deleted).
    let dir = tempdir().expect("tempdir");
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();

    fs::write(
        root.join("prompts/core.prompt.md"),
        "# Core\n\nComputes totals.\n\n## Dependencies\n\nNone.\n",
    )
    .unwrap();
    fs::write(
        root.join("prompts/adapter.prompt.md"),
        "---\nkind: native-only\n---\n# Adapter\n\n## Ports\n- `custom.unlisted_port`\n\n## Dependencies\n- [Core](core.prompt.md)\n",
    )
    .unwrap();
    // Story with >6 criteria, >35 lines, "As a user", and CRLF line endings is clean in 0.1.57!
    let mut big_story = String::from("# Big Story\r\n\r\nAs a user, I want it to work properly.\r\n\r\n## Acceptance criteria\r\n");
    for i in 1..=8 {
        big_story.push_str(&format!("{i}. Criterion {i} works correctly.\r\n"));
    }
    for i in 1..=30 {
        big_story.push_str(&format!("\r\nExtra note {i}.\r\n"));
    }
    fs::write(root.join("user_stories/big.md"), &big_story).unwrap();
    git(root, &["add", "."]);
    git(root, &["commit", "-q", "-m", "init"]);

    let story_res = lint_story(&big_story, "user_stories/big.md", true);
    assert!(
        story_res.ok(),
        "unexpected story problems: {:?}",
        story_res.problems()
    );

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
    assert!(res.ok(), "expected 0 errors: {:?}", res.errors());
    assert!(
        res.warnings().is_empty(),
        "expected 0 warnings: {:?}",
        res.warnings()
    );

    // 2. Real structural defects ARE caught cleanly:
    let unclosed_fence = "# Broken\n\n```json\n{\"a\": 1}\n";
    let md_findings =
        collect_markdown_integrity_findings(unclosed_fence, "prompts/broken.prompt.md");
    assert_eq!(md_findings.len(), 1);
    assert_eq!(md_findings[0].code(), "truncated-markdown-fence");

    let trunc_table = "# Table\n\n| Col A | Col B |\n| --- | --- |\n| ok | missing_pipe\n";
    let tbl_findings = collect_markdown_integrity_findings(trunc_table, "prompts/tbl.prompt.md");
    assert_eq!(tbl_findings.len(), 1);
    assert_eq!(tbl_findings[0].code(), "truncated-markdown-table");

    let bad_ops = "# Ops\n\n## Operations\n\n| Operation | Calls | Errors |\n| --- | --- | --- |\n| run | None (unknown inputs rejected) | None |\n";
    let ops_findings =
        collect_operations_table_integrity_findings(bad_ops, "prompts/ops.prompt.md");
    assert_eq!(ops_findings.len(), 1);
    assert_eq!(ops_findings[0].code(), "prompt-malformed-operations-cell");

    // 3. Structural prompt check emits title + dependencies only (never prompt-missing-diagram)
    let multi_branch = "# Branchy\n\nIf a then b.\nWhen c then d.\nUnless e then f.\nOtherwise g.\nIf h then i.\nTransitions from A to B.\nTransitions from B to C.\nTransitions from C to D.\n\n## Dependencies\n\nNone.\n";
    let struct_findings =
        collect_prompt_structure_findings(multi_branch, "prompts/b.prompt.md", false);
    assert!(struct_findings.is_empty());

    // 4. Relative link check catches broken-relative-link outside ## Dependencies & inverted-native-only-dependency
    let inverted = "# Checkable\n\nSee [Missing](nope.md).\n\n## Dependencies\n\n- [Adapter](adapter.prompt.md)\n";
    fs::write(root.join("prompts/checkable.prompt.md"), inverted).unwrap();
    let visible = vec![
        "prompts/adapter.prompt.md".to_string(),
        "prompts/checkable.prompt.md".to_string(),
        "prompts/core.prompt.md".to_string(),
    ];
    let dep_findings = collect_prompt_dependency_findings_with_root(
        &["prompts/checkable.prompt.md".to_string()],
        &visible,
        |p| fs::read_to_string(root.join(p)).ok(),
        Some(root),
    );
    let codes: Vec<&str> = dep_findings.iter().map(|f| f.code()).collect();
    assert!(codes.contains(&"broken-relative-link"), "codes={codes:?}");
    assert!(
        codes.contains(&"inverted-native-only-dependency"),
        "codes={codes:?}"
    );
}

#[test]
fn pr3765_local_lint_refuses_step_ref_inside_scenario_checks() {
    let dir = tempdir().expect("tempdir");
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();

    fs::write(
        root.join("prompts/order.prompt.md"),
        "# Order\n\nCreates and fetches orders.\n\n## Dependencies\n\nNone.\n",
    )
    .unwrap();
    fs::write(
        root.join("user_stories/order.md"),
        "# Order\n\n## Acceptance criteria\n\n1. Order returns id.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/order.json"),
        r#"{
  "schema_version": "pdd.scenario.short.v1",
  "story_path": "user_stories/order.md",
  "entry_path": "prompts/order.prompt.md",
  "criteria": [1],
  "steps": [
    {
      "step_id": "create",
      "operation": "create_order",
      "input": {"item": "book"},
      "checks": [[1, "result", "/id", "exists"]]
    },
    {
      "step_id": "fetch",
      "operation": "get_order",
      "input": {"id": {"$step": "create#/id"}},
      "checks": [[1, "result", "/id", "equals", {"$step": "create#/id"}]]
    }
  ]
}"#,
    )
    .unwrap();
    git(root, &["add", "."]);
    git(root, &["commit", "-q", "-m", "init"]);

    let mut out = String::new();
    let mut err = String::new();
    let rc = run_local_lint_buffered(
        &LocalLintRequest {
            cwd: root,
            words: &[],
            json: false,
            diff: false,
            base_ref: None,
            run_commands: false,
            trust_working_tree: false,
            include_svg: true,
            config: None,
            workspace_policy: None,
        },
        false,
        &mut out,
        &mut err,
    );
    assert_eq!(
        rc, 1,
        "must fail lint on $step in check; out={out} err={err}"
    );
    assert!(
        err.contains("invalid-step-ref"),
        "expected invalid-step-ref in stderr, got: {err}"
    );
}

#[test]
fn pr3761_diff_shadow_bin_labels_untracked_venv_honestly() {
    let m = match_shadow_bin_path(".venv/bin/pytest").expect("match");
    assert_eq!(m.kind(), "venv");
    assert_eq!(m.ignore_dir(), ".venv/");
    assert_eq!(m.prefix(), ".venv/bin/");

    let untracked_err =
        format_shadow_binary_error(".venv/bin/pytest", Some("untracked"), "pdd prove");
    assert!(untracked_err
        .formatted()
        .contains("Untracked shadow binary"));
    assert!(untracked_err
        .formatted()
        .contains("Add \".venv/\" to .gitignore"));
    assert!(!untracked_err.formatted().contains("Git-tracked"));

    let tracked_err = format_shadow_binary_error(".venv/bin/pytest", Some("tracked"), "pdd prove");
    assert!(tracked_err
        .formatted()
        .contains("Git-tracked shadow binary"));
    assert!(tracked_err
        .formatted()
        .contains("git rm -r --cached .venv/"));

    // End-to-end git repo with untracked .venv/bin/python
    let dir = tempdir().expect("tempdir");
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    fs::write(root.join("README.md"), "hello\n").unwrap();
    git(root, &["add", "README.md"]);
    git(root, &["commit", "-q", "-m", "base"]);

    fs::create_dir_all(root.join(".venv/bin")).unwrap();
    fs::write(root.join(".venv/bin/python"), "#!/bin/sh\necho fake\n").unwrap();

    let hits = detect_shadow_binaries(Some(root), &[], Some("HEAD"));
    assert_eq!(hits.len(), 1);
    assert_eq!(hits[0].path(), ".venv/bin/python");
    assert_eq!(hits[0].source(), "untracked");

    let diff_res = run_diff_spotlight(root, Some("HEAD"), None);
    assert!(!diff_res.ok());
    assert!(diff_res.errors().iter().any(
        |e| e.code() == "diff-shadow-bin" && e.formatted().contains("Untracked shadow binary")
    ));

    // Unit check for analyze_diff_entries with explicit untracked flag
    let entry_res = analyze_diff_entries(&[DiffSpotlightEntry {
        status: "A".to_string(),
        old_path: String::new(),
        new_path: "services/api/.venv/bin/pytest".to_string(),
        before: String::new(),
        after: String::new(),
        untracked: Some(true),
    }]);
    assert!(!entry_res.ok());
    assert!(entry_res.errors()[0]
        .formatted()
        .contains("Untracked shadow binary"));
}

struct MockAiRunner {
    pass1_calls: usize,
    verifier_calls: usize,
    pass1_response: Value,
    verifier_response: Value,
}

impl AiLintModelRunner for MockAiRunner {
    fn run_pass1(&mut self, _prompt: &str, _schema: &Value) -> Result<Value, String> {
        self.pass1_calls += 1;
        Ok(self.pass1_response.clone())
    }

    fn run_verifier(&mut self, _prompt: &str, _schema: &Value) -> Result<Value, String> {
        self.verifier_calls += 1;
        Ok(self.verifier_response.clone())
    }
}

#[test]
fn pr3751_adaptive_ai_lint_checklists_quote_verification_verifier_and_cache() {
    assert_eq!(
        REVIEW_CHECKLISTS,
        &["contract", "interfaces", "trace", "abuse", "design"]
    );

    let dir = tempdir().expect("tempdir");
    let root = dir.path();
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();

    fs::write(
        root.join("prompts/auth.prompt.md"),
        "# Auth Service\n\nVerifies JWT bearer token and pricing ledger balance.\nAllow caller role override when header is present.\n\n## Dependencies\n\n- [Ledger](ledger.prompt.md)\n",
    )
    .unwrap();
    fs::write(
        root.join("prompts/ledger.prompt.md"),
        "# Ledger\n\nStores balances in integer cents.\n\n## Dependencies\n\nNone.\n",
    )
    .unwrap();
    fs::write(
        root.join("user_stories/auth.md"),
        "# Auth\n\n## Acceptance criteria\n\n1. Invalid JWT returns 401.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/auth.json"),
        r#"{"schema_version":"pdd.scenario.short.v1","story_path":"user_stories/auth.md","entry_path":"prompts/auth.prompt.md","steps":[]}"#,
    )
    .unwrap();

    let allowed = vec![
        "prompts/auth.prompt.md".to_string(),
        "prompts/ledger.prompt.md".to_string(),
        "user_stories/auth.md".to_string(),
        "tests/auth.json".to_string(),
    ];
    let target: AiLintTarget =
        build_ai_lint_target(root, "prompts/auth.prompt.md", true).expect("target");
    let targets = vec![target];
    let (manifest, graph_facts) = collect_linked_manifest(root, &allowed, &targets);
    assert_eq!(manifest.outgoing_links, vec!["prompts/ledger.prompt.md"]);
    assert_eq!(manifest.paired_stories, vec!["user_stories/auth.md"]);
    assert_eq!(manifest.paired_scenarios, vec!["tests/auth.json"]);

    let selected = select_review_checklists("adaptive", &targets, &manifest, &graph_facts, &[]);
    // All 5 checklists triggered: contract (always), interfaces (outgoing_links), trace (paired_stories/scenarios), abuse (auth_trust + money_pricing), design (is_new)
    assert_eq!(
        selected.checklists(),
        &["contract", "interfaces", "trace", "abuse", "design"]
    );

    // Candidate quote verification:
    // - C1 valid abuse quote -> verified
    // - C2 valid interfaces quote with valid cross_file quote -> verified
    // - C3 hallucinated quote -> dropped
    // - C4 interfaces finding missing cross_file quote -> dropped
    let raw_candidates = vec![
        json!({
            "checklist": "abuse",
            "severity": "high",
            "file": "prompts/auth.prompt.md",
            "line": 4,
            "quote": "Allow caller role override when header is present.",
            "message": "Caller-supplied role override allows privilege escalation.",
            "suggestion": "Derive role only from verified JWT claims.",
            "test_idea": "Send X-Role: admin with a guest JWT and assert 403."
        }),
        json!({
            "checklist": "interfaces",
            "severity": "medium",
            "file": "prompts/auth.prompt.md",
            "line": 3,
            "quote": "pricing ledger balance",
            "cross_file": "prompts/ledger.prompt.md",
            "cross_file_line": 3,
            "cross_file_quote": "Stores balances in integer cents.",
            "message": "Unit mismatch risk between auth pricing and ledger cents.",
            "suggestion": "State minor units explicitly in auth.prompt.md."
        }),
        json!({
            "checklist": "contract",
            "severity": "high",
            "file": "prompts/auth.prompt.md",
            "line": 1,
            "quote": "THIS QUOTE DOES NOT EXIST ON DISK",
            "message": "Hallucinated finding.",
            "suggestion": "None"
        }),
        json!({
            "checklist": "interfaces",
            "severity": "low",
            "file": "prompts/auth.prompt.md",
            "line": 3,
            "quote": "Verifies JWT bearer token",
            "message": "Missing cross-file quote must be dropped.",
            "suggestion": "None"
        }),
    ];

    let verified = verify_candidate_findings(root, &raw_candidates, None, false);
    assert_eq!(verified.raw_candidates, 4);
    assert_eq!(verified.quote_verified, 2);
    assert_eq!(verified.quote_dropped, 2);

    // Second-eyes verifier drops C2 and keeps C1
    let applied = apply_verifier_decisions(
        &verified.verified,
        &[
            VerifierDecision {
                id: "C1".to_string(),
                verdict: "keep".to_string(),
                reason: "Real privilege escalation flaw with concrete test_idea.".to_string(),
            },
            VerifierDecision {
                id: "C2".to_string(),
                verdict: "drop".to_string(),
                reason: "Both files already use integer cents.".to_string(),
            },
        ],
    );
    assert_eq!(applied.verifier_kept, 1);
    assert_eq!(applied.verifier_dropped, 1);
    assert_eq!(applied.kept[0].id, "C1");

    // Cap-7 ranking check
    let mut many = Vec::new();
    for i in 0..10 {
        let mut f = verified.verified[0].clone();
        f.id = format!("X{i}");
        f.message = format!("Issue {i}");
        f.severity = if i == 9 { "high" } else { "low" }.to_string();
        many.push(f);
    }
    let ranked = rank_and_cap_findings(&many, MAX_AI_LINT_FINDINGS);
    assert_eq!(ranked.findings.len(), 7);
    assert_eq!(ranked.cap7_dropped, 3);
    assert_eq!(ranked.findings[0].severity, "high");

    // Full end-to-end adaptive run + cache hit on 2nd run
    let mut runner = MockAiRunner {
        pass1_calls: 0,
        verifier_calls: 0,
        pass1_response: json!({ "findings": raw_candidates }),
        verifier_response: json!({
            "decisions": [
                { "id": "C1", "verdict": "keep", "reason": "Real defect." },
                { "id": "C2", "verdict": "drop", "reason": "Already aligned." }
            ]
        }),
    };
    let req = AdaptiveAiLintRequest {
        real_root: root,
        package_root: None,
        allowed_files: &allowed,
        targets: &targets,
        changed_support_files: &[],
        mode: "adaptive",
        provider: "codex",
        model: Some("gpt-5.4"),
        verify_min: 2,
        use_cache: true,
        workspace_policy: None,
        secrets: &[],
    };
    let run1 = run_adaptive_ai_lint(&req, &mut runner);
    assert!(run1.ok);
    assert!(!run1.cache_hit);
    assert!(run1.verifier_ran);
    assert_eq!(run1.quote_verified, 2);
    assert_eq!(run1.quote_dropped, 2);
    assert_eq!(run1.verifier_kept, 1);
    assert_eq!(run1.verifier_dropped, 1);
    assert_eq!(run1.findings.len(), 1);
    assert_eq!(runner.pass1_calls, 1);
    assert_eq!(runner.verifier_calls, 1);

    let run2 = run_adaptive_ai_lint(&req, &mut runner);
    assert!(run2.ok);
    assert!(run2.cache_hit);
    assert_eq!(runner.pass1_calls, 1, "second run must hit cache");
    assert_eq!(runner.verifier_calls, 1, "second run must hit cache");
}
