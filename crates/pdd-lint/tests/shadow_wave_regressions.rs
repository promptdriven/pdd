use pdd_lint::story::lint_story;
use pdd_lint::ui::svg_xml::validate_svg_xml;

#[test]
fn story_missing_criteria_matches_clean_wording_and_first_non_empty_line() {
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
        "Story paired with a scenario JSON has 0 acceptance criteria. Add \"## Acceptance criteria\" with concrete, user-observable acceptance items."
    );
    assert_eq!(
        p.fix(),
        "Add numbered acceptance criteria under \"## Acceptance criteria\" in user_stories/bare.md"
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
