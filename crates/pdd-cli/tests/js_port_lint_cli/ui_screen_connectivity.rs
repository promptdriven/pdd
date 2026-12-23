use super::*;

const HOME: &str = "prompts/phone/home.prompt.md";
const TOUR: &str = "prompts/phone/tour.prompt.md";
const HELP: &str = "prompts/phone/help.prompt.md";
const ORPHAN: &str = "prompts/phone/orphan.prompt.md";

fn screen(sandbox: &Sandbox, path: &str, body: &str) {
    sandbox.write(
        path,
        &format!("---\nkind: screen\n---\n# Screen\n\n{body}\n"),
    );
}

#[test]
fn ui_screen_connectivity_reports_dead_ends_one_way_loops_and_unreachable_screens() {
    let sandbox = Sandbox::new();
    sandbox.init("main");
    screen(&sandbox, HOME, "[Tour](tour.prompt.md)");
    screen(&sandbox, TOUR, "[Help](help.prompt.md)");
    screen(&sandbox, HELP, "[Tour](tour.prompt.md)");
    screen(&sandbox, ORPHAN, "An unreachable screen.");
    screen(&sandbox, "prompts/other/help.prompt.md", "Another surface.");
    sandbox.write(
        "prompts/phone/testdata/fixture.prompt.md",
        "---\nkind: screen\n---\n# Fixture\n",
    );

    let check = sandbox.run(&["lint", "--json"]);
    assert_eq!(check.code, 0, "{check:?}");
    let doc = check.json();
    for path in [TOUR, HELP] {
        assert!(has_finding(&doc, "ui-one-way-screen", path), "{doc:#}");
        assert!(!has_finding(&doc, "ui-dead-end-screen", path), "{doc:#}");
    }
    assert!(
        has_finding(&doc, "ui-unreachable-screen", ORPHAN),
        "{doc:#}"
    );
    assert!(!has_finding(&doc, "ui-dead-end-screen", ORPHAN), "{doc:#}");
    assert!(
        !has_finding(
            &doc,
            "ui-unreachable-screen",
            "prompts/other/help.prompt.md"
        ),
        "{doc:#}"
    );
    assert!(
        !has_finding(
            &doc,
            "ui-unreachable-screen",
            "prompts/phone/testdata/fixture.prompt.md"
        ),
        "{doc:#}"
    );
    assert_eq!(sandbox.run(&["lint", "--fail-on-warning"]).code, 1);

    screen(
        &sandbox,
        HELP,
        r"\[Home](home.prompt.md) and `[Tour](tour.prompt.md)`",
    );
    let doc = sandbox.run(&["lint", HELP, "--json"]).json();
    assert!(has_finding(&doc, "ui-dead-end-screen", HELP), "{doc:#}");
    assert!(!has_finding(&doc, "ui-one-way-screen", HELP), "{doc:#}");

    screen(
        &sandbox,
        HELP,
        "## [Home](/prompts/phone/home.prompt.md#start (Return))",
    );
    screen(
        &sandbox,
        HOME,
        "[Tour](tour.prompt.md) and [Done](orphan.prompt.md)",
    );
    screen(&sandbox, ORPHAN, "<!-- pdd:terminal-screen -->");
    let check = sandbox.run(&["lint", "--json", "--fail-on-warning"]);
    assert_eq!(check.code, 0, "{check:?}");
}

#[test]
fn configured_ui_entry_drives_connectivity_even_when_another_screen_is_named_home() {
    let sandbox = Sandbox::new();
    sandbox.init("main");
    screen(&sandbox, HOME, "[Tour](tour.prompt.md)");
    sandbox.write(TOUR, "---\nkind: screen\nterminal: true\n---\n# Tour\n");
    let check = sandbox.run(&["lint", "--json", "--fail-on-warning"]);
    assert_eq!(check.code, 0, "{check:?}");

    sandbox.write("pdd.json", r#"{"entry":"./prompts/phone/tour.prompt.md"}"#);
    let doc = sandbox.run(&["lint", "--json"]).json();
    assert!(has_finding(&doc, "ui-unreachable-screen", HOME), "{doc:#}");
    assert!(!has_finding(&doc, "ui-dead-end-screen", TOUR), "{doc:#}");

    sandbox.write("pdd.json", r#"{"entry":"prompts/phone/tour.prompt.md","lint":{"rules":{"ui-unreachable-screen":"off"}}}"#);
    let check = sandbox.run(&["lint", "--json", "--fail-on-warning"]);
    assert_eq!(check.code, 0, "{check:?}");
}

#[test]
fn two_way_navigation_preserves_entry_fresh_open_and_real_dependency_cycles() {
    let sandbox = Sandbox::new();
    sandbox.init("main");
    screen(&sandbox, HOME, "## Dependencies\n\n[Tour](tour.prompt.md)");
    screen(
        &sandbox,
        TOUR,
        "## Dependencies\n\n[Home](home.prompt.md)\n\n## Interface (Calls)\n\n| Operation | Calls |\n| --- | --- |\n| `render` | `missing_service.read` |",
    );
    sandbox.write(
        "user_stories/home.md",
        "# Open Home\n\nAs a shopper, I want to open Home, so that I see the menu.\n\n## Acceptance criteria\n\n1. **open-menu** Opening Home shows the menu.\n",
    );
    sandbox.write_json(
        "tests/home.json",
        &json!({
            "entry_path": HOME,
            "steps": [{
                "id": "open",
                "op": "render",
                "input": {"state": {"session_id": "example"}},
                "checks": {"open-menu": [["html_text", "h1#title", "=", "Menu"]]}
            }]
        }),
    );
    let check = sandbox.run(&["lint", "tests/home.json", "--json"]);
    assert_eq!(check.code, 0, "{check:?}");
    let doc = check.json();
    assert!(has_finding(&doc, "ui-missing-fresh-open", HOME), "{doc:#}");
    assert!(
        codes_at(&doc, "prompt-dependency-cycle").is_empty(),
        "{doc:#}"
    );
    assert!(codes_at(&doc, "unknown-target").is_empty(), "{doc:#}");

    screen(
        &sandbox,
        TOUR,
        "## Dependencies\n\n[Home](home.prompt.md)\n[Router](router.prompt.md)",
    );
    let router = "prompts/phone/router.prompt.md";
    sandbox.write(
        router,
        "# Router\n\n## Dependencies\n\n[Home](home.prompt.md)\n",
    );
    let doc = sandbox.run(&["lint", "--json"]).json();
    assert_eq!(
        codes_at(&doc, "prompt-dependency-cycle").len(),
        1,
        "{doc:#}"
    );
    let cycle = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|finding| finding["code"] == "prompt-dependency-cycle")
        .unwrap();
    assert!(
        cycle["formatted"]
            .as_str()
            .unwrap()
            .contains("router.prompt.md"),
        "{cycle:#}"
    );
}
