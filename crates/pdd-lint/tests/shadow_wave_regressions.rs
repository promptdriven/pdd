use pdd_lint::rules::prompt_rules::collect_prompt_structure_findings;
use pdd_lint::story::{collect_story_unbound_criteria_findings, lint_story};
use pdd_lint::ui::svg_xml::validate_svg_xml;

#[test]
fn story_missing_criteria_matches_0157_wording_and_first_non_empty_line() {
    let text = "\n# Bare Story\n\nAs a user, I want something.\n";
    let res = lint_story(text, "user_stories/bare.md", true);
    assert!(!res.ok());
    let p = res
        .problems()
        .iter()
        .find(|p| p.code() == "story-missing-criteria")
        .expect("expected story-missing-criteria");
    assert_eq!(p.line(), 2);
    assert_eq!(
        p.message(),
        "Story is missing an \"## Acceptance criteria\" section. Add \"## Acceptance criteria\" with 1 to 6 concrete, user-observable acceptance items."
    );
    assert_eq!(
        p.fix(),
        "Add a \"## Acceptance criteria\" section to user_stories/bare.md with 1 to 6 numbered, user-observable checks"
    );
}

#[test]
fn story_unbound_criteria_groups_per_story_with_story_coverage_category() {
    let story = "# Sample\n\n## Acceptance criteria\n1. first criterion\n2. second criterion\n";
    let scenario = r#"{"story_path":"user_stories/sample.md","steps":[]}"#;
    let stories = vec!["user_stories/sample.md".to_string()];
    let files = vec![
        "user_stories/sample.md".to_string(),
        "tests/sample.json".to_string(),
    ];
    let findings = collect_story_unbound_criteria_findings(
        &stories,
        &files,
        |rel| match rel {
            "user_stories/sample.md" => Some(story.to_string()),
            "tests/sample.json" => Some(scenario.to_string()),
            _ => None,
        },
        false,
    );
    assert_eq!(findings.len(), 1);
    assert_eq!(findings[0].code(), "story-unbound-criteria");
    assert_eq!(findings[0].category(), "Story coverage");
    assert!(
        findings[0].detail().contains("1") && findings[0].detail().contains("2"),
        "unexpected detail: {}",
        findings[0].detail()
    );
}

#[test]
fn svg_xml_unexpected_close_tag_reports_malformed_xml_closing_tag() {
    let broken = "<svg viewBox=\"0 0 10 10\"><g><rect/></svg></g>";
    let err = validate_svg_xml(broken).expect_err("expected xml error");
    assert!(
        err.1.contains("malformed XML closing tag"),
        "unexpected error detail: {}",
        err.1
    );
}

#[test]
fn missing_prompt_title_fix_uses_line_1_wording() {
    let findings = collect_prompt_structure_findings(
        "Plain paragraph with no H1 heading.\n",
        "prompts/foo.prompt.md",
        false,
    );
    let hdr = findings
        .iter()
        .find(|f| f.code() == "prompt-missing-title")
        .expect("expected prompt-missing-title");
    assert!(
        hdr.fix()
            .unwrap_or("")
            .contains("to line 1 of prompts/foo.prompt.md"),
        "unexpected fix: {:?}",
        hdr.fix()
    );
}

#[test]
fn js_locale_cmp_sorts_underscore_before_dot_like_node() {
    use pdd_lint::rules::js_locale_cmp;
    use std::cmp::Ordering;
    assert_eq!(
        js_locale_cmp(
            "prompts/modules/src/pdd_link/access_handoff.py.prompt.md",
            "prompts/modules/src/pdd_link/access.py.prompt.md",
        ),
        Ordering::Less
    );
    assert_eq!(
        js_locale_cmp(
            "user_stories/story__orchestrator_result_handlers.md",
            "user_stories/story__orchestrator.md",
        ),
        Ordering::Less
    );
}
