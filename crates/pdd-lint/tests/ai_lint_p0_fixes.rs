//! Regression tests for P0/P1/P2 fixes in `pdd lint --ai`:
//! - Bug #1: Pass 1 & Pass 2 inline bounded linked-file excerpts with exact 1-based line numbers
//!   (including anchored contract slicing and head/tail truncation for large scenarios) so
//!   tool-less read-only providers like Codex see linked evidence.
//! - Bug #4: Pass 1 schema & Pass 2 verifier prompt use canonical `contracts|coverage|security`,
//!   and `verify_candidate_findings` preserves `coverage`/`security` and maps legacy aliases.
//! - Bug #5: `graph_facts.cycles` excludes pure navigation UI screen cycles while preserving
//!   non-screen and mixed cycles.

use pdd_lint::ai_lint::{
    build_adaptive_lint_prompt, build_adaptive_lint_prompt_with_context, build_ai_lint_target,
    build_verifier_prompt, build_verifier_prompt_with_context, collect_linked_manifest,
    collect_pass1_linked_excerpts, collect_verifier_linked_excerpts, load_checklist_docs,
    verify_candidate_findings,
};
use serde_json::json;
use std::fs;
use tempfile::tempdir;

#[test]
fn pass1_and_pass2_inline_linked_files_with_exact_line_numbers_and_anchored_contract_slicing() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("contracts")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();

    // Build a >10 KiB contract where `#stop_saved` lives near line 260.
    let mut big_contract = String::from("# Server Agents Contract\n\n## Intro\n\n");
    for i in 1..=250 {
        big_contract.push_str(&format!(
            "Padding line {i:03} describing unrelated agent operations with extra text.\n"
        ));
    }
    big_contract.push_str("\n### `stop_saved`\n\n");
    big_contract
        .push_str("Required response field: `stop_id` (string), `additionalProperties: false`.\n");
    big_contract.push_str("Secret marker: sk-live-contract-secret-999\n");
    big_contract.push_str("\n### `other_section`\n\nUnrelated tail section.\n");

    let stop_saved_line = big_contract
        .lines()
        .position(|l| l.contains("Required response field: `stop_id`"))
        .unwrap()
        + 1;
    assert!(stop_saved_line > 200);
    assert!(big_contract.len() > 10_000);

    fs::write(root.join("contracts/server-agents.md"), &big_contract).unwrap();
    fs::write(
        root.join("prompts/guards.prompt.md"),
        "# Guards\n\n## Dependencies\n\n- [stop_saved](../contracts/server-agents.md#stop_saved)\n\n## Rules\n\nReply `stop_saved` with field `id`.\n",
    )
    .unwrap();
    fs::write(
        root.join("user_stories/guards.md"),
        "# Stop request\n\nAs a user, I want to stop outreach.\n\n## Acceptance criteria\n\n1. **stops-stay** Replies with `stop_id`.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/guards.json"),
        json!({
            "entry_path": "prompts/guards.prompt.md",
            "steps": [{
                "id": "stop",
                "op": "stop_request",
                "input": {},
                "checks": {"stops-stay": [["result", "/stop_id", "=", "s1"]]}
            }]
        })
        .to_string(),
    )
    .unwrap();

    let allowed = vec![
        "contracts/server-agents.md".to_string(),
        "prompts/guards.prompt.md".to_string(),
        "tests/guards.json".to_string(),
        "user_stories/guards.md".to_string(),
    ];
    let target = build_ai_lint_target(root, "prompts/guards.prompt.md", false).unwrap();
    let targets = vec![target];
    let (manifest, facts) = collect_linked_manifest(root, &allowed, &targets);
    let secrets = vec!["sk-live-contract-secret-999".to_string()];

    // Pass 1 excerpts inline anchored contract section with true 1-based line numbers + paired test/story.
    let pass1_excerpts =
        collect_pass1_linked_excerpts(root, &targets, &manifest, &facts, None, &secrets);
    let contract_ex = pass1_excerpts
        .iter()
        .find(|e| e.path == "contracts/server-agents.md")
        .expect("contract excerpt missing");
    assert!(
        contract_ex.label.contains("#stop_saved"),
        "expected anchored slice label, got: {}",
        contract_ex.label
    );
    assert!(
        contract_ex.content.contains(&format!(
            "{stop_saved_line}: Required response field: `stop_id`"
        )),
        "expected true 1-based line number {stop_saved_line} in excerpt:\n{}",
        contract_ex.content
    );
    assert!(
        !contract_ex.content.contains("Unrelated tail section"),
        "unanchored section should be omitted when slicing"
    );
    assert!(
        !contract_ex.content.contains("sk-live-contract-secret-999"),
        "secret must be redacted in linked excerpt"
    );
    assert!(
        pass1_excerpts.iter().any(|e| e.path == "tests/guards.json"),
        "paired scenario must be inlined for tool-less providers"
    );
    assert!(
        pass1_excerpts
            .iter()
            .any(|e| e.path == "user_stories/guards.md"),
        "paired story must be inlined for tool-less providers"
    );

    let docs = load_checklist_docs(&["contracts".to_string(), "coverage".to_string()], None);
    let p1_prompt = build_adaptive_lint_prompt_with_context(
        &targets,
        &docs,
        &manifest,
        &facts,
        &secrets,
        None,
        &pass1_excerpts,
    );
    assert!(p1_prompt.contains("=== LINKED FILES (EXCERPTS WITH 1-BASED LINE NUMBERS"));
    assert!(p1_prompt.contains(&format!(
        "{stop_saved_line}: Required response field: `stop_id`"
    )));

    // Verify a cross-file candidate citing the exact contract line & quote.
    let qv = verify_candidate_findings(
        root,
        &[json!({
            "checklist": "contracts",
            "severity": "high",
            "file": "prompts/guards.prompt.md",
            "line": 9,
            "quote": "Reply `stop_saved` with field `id`.",
            "cross_file": "contracts/server-agents.md",
            "cross_file_line": stop_saved_line,
            "cross_file_quote": "Required response field: `stop_id` (string), `additionalProperties: false`.",
            "message": "Field name `id` disagrees with contract `stop_id`.",
            "suggestion": "Rename `id` to `stop_id`."
        })],
        None,
        false,
    );
    assert_eq!(qv.quote_verified, 1, "dropped: {:?}", qv.dropped);

    // Pass 2 verifier excerpts inline the cited cross-file line window with exact 1-based line numbers.
    let v_excerpts = collect_verifier_linked_excerpts(
        root,
        &qv.verified,
        &targets,
        &manifest,
        &facts,
        None,
        &secrets,
    );
    let v_prompt = build_verifier_prompt_with_context(
        &qv.verified,
        &targets,
        &manifest,
        &secrets,
        &v_excerpts,
    );
    assert!(v_prompt.contains("--- LINKED FILE: contracts/server-agents.md"));
    assert!(v_prompt.contains(&format!(
        "{stop_saved_line}: Required response field: `stop_id`"
    )));
    assert!(v_prompt.contains("--- LINKED FILE: tests/guards.json"));
}

#[test]
fn pass1_and_pass2_prompts_use_canonical_checklists_and_verify_preserves_categories() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::write(
        root.join("prompts/ledger.prompt.md"),
        "# Ledger\n\n`get_balance` is strictly read-only and never mutates `/balances`.\n",
    )
    .unwrap();
    let target = build_ai_lint_target(root, "prompts/ledger.prompt.md", false).unwrap();
    let targets = vec![target];
    let allowed = vec!["prompts/ledger.prompt.md".to_string()];
    let (manifest, facts) = collect_linked_manifest(root, &allowed, &targets);

    let p1 = build_adaptive_lint_prompt(&targets, &[], &manifest, &facts, &[]);
    assert!(
        p1.contains(r#""checklist":"contracts|coverage|security""#),
        "Pass 1 prompt must advertise canonical checklists"
    );
    assert!(
        !p1.contains("contract|interfaces|trace|abuse|design|architecture"),
        "Pass 1 prompt must not contain stale v1 checklist schema"
    );

    let qv = verify_candidate_findings(
        root,
        &[
            json!({
                "checklist": "coverage",
                "severity": "high",
                "file": "prompts/ledger.prompt.md",
                "line": 3,
                "quote": "`get_balance` is strictly read-only and never mutates `/balances`.",
                "message": "Scenario expects mutation.",
                "suggestion": "Fix scenario."
            }),
            json!({
                "checklist": "security",
                "severity": "high",
                "file": "prompts/ledger.prompt.md",
                "line": 3,
                "quote": "strictly read-only and never mutates",
                "message": "Missing auth check.",
                "suggestion": "Require token.",
                "test_idea": "Call without token and expect 401."
            }),
            json!({
                "checklist": "trace",
                "severity": "medium",
                "file": "prompts/ledger.prompt.md",
                "line": 3,
                "quote": "`get_balance` is strictly read-only",
                "message": "Legacy trace label.",
                "suggestion": "Add negative case."
            }),
            json!({
                "checklist": "abuse",
                "severity": "medium",
                "file": "prompts/ledger.prompt.md",
                "line": 3,
                "quote": "never mutates `/balances`.",
                "message": "Legacy abuse label.",
                "suggestion": "Enforce tenant check.",
                "test_idea": "Cross-tenant read returns 403."
            }),
        ],
        None,
        false,
    );
    assert_eq!(qv.quote_verified, 4, "dropped: {:?}", qv.dropped);
    assert_eq!(qv.verified[0].checklist, "coverage");
    assert_eq!(qv.verified[1].checklist, "security");
    assert_eq!(qv.verified[2].checklist, "coverage");
    assert_eq!(qv.verified[3].checklist, "security");

    let p2 = build_verifier_prompt(&qv.verified, &targets, &manifest, &[]);
    assert!(p2.contains(r#"From checklist "security""#));
    assert!(p2.contains(r#"For "coverage" findings"#));
    assert!(p2.contains(r#"For "contracts" findings"#));
    assert!(!p2.contains(r#"From checklist "abuse""#));
    assert!(!p2.contains(r#"For "trace" findings"#));
}

#[test]
fn graph_facts_cycles_skips_pure_ui_screen_navigation_but_keeps_non_screen_cycles() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("prompts/ui")).unwrap();

    // Two-way UI screen navigation (home <-> settings): NOT an architecture cycle.
    fs::write(
        root.join("prompts/ui/home.prompt.md"),
        "---\nkind: screen\n---\n# Home\n\n## Dependencies\n\n- [Settings](settings.prompt.md)\n",
    )
    .unwrap();
    fs::write(
        root.join("prompts/ui/settings.prompt.md"),
        "---\nkind: screen\n---\n# Settings\n\n## Dependencies\n\n- [Home](home.prompt.md)\n",
    )
    .unwrap();

    // Non-screen logic cycle (a <-> b): MUST still be flagged as a cycle.
    fs::write(
        root.join("prompts/a.prompt.md"),
        "# A\n\n## Dependencies\n\n- [B](b.prompt.md)\n",
    )
    .unwrap();
    fs::write(
        root.join("prompts/b.prompt.md"),
        "# B\n\n## Dependencies\n\n- [A](a.prompt.md)\n",
    )
    .unwrap();

    let allowed = vec![
        "prompts/a.prompt.md".to_string(),
        "prompts/b.prompt.md".to_string(),
        "prompts/ui/home.prompt.md".to_string(),
        "prompts/ui/settings.prompt.md".to_string(),
    ];

    let screen_targets = vec![
        build_ai_lint_target(root, "prompts/ui/home.prompt.md", false).unwrap(),
        build_ai_lint_target(root, "prompts/ui/settings.prompt.md", false).unwrap(),
    ];
    let (_, screen_facts) = collect_linked_manifest(root, &allowed, &screen_targets);
    assert!(
        screen_facts.cycles.is_empty(),
        "pure UI screen navigation cycle must not be flagged: {:?}",
        screen_facts.cycles
    );

    let logic_targets = vec![
        build_ai_lint_target(root, "prompts/a.prompt.md", false).unwrap(),
        build_ai_lint_target(root, "prompts/b.prompt.md", false).unwrap(),
    ];
    let (_, logic_facts) = collect_linked_manifest(root, &allowed, &logic_targets);
    assert!(
        !logic_facts.cycles.is_empty(),
        "non-screen dependency cycle must still be flagged"
    );
}
