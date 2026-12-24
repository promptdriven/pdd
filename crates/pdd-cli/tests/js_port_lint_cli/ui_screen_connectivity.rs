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

#[test]
fn nested_multi_surface_layouts_and_multi_entry_pdd_json_isolate_without_hiding_defects() {
    // 1. Zero-config nested surfaces with home stems under prompts/v2/ (single + paired).
    let sandbox = Sandbox::new();
    sandbox.init("main");
    let a_home = "prompts/v2/surface_a/home.prompt.md";
    let a_detail = "prompts/v2/surface_a/detail.prompt.md";
    let b_home = "prompts/v2/surface_b/home.prompt.md";
    screen(&sandbox, a_home, "An independent view.");
    screen(&sandbox, b_home, "An independent view.");
    let check = sandbox.run(&["lint", "--json", "--fail-on-warning"]);
    assert_eq!(check.code, 0, "{check:?}");

    screen(&sandbox, a_home, "[Detail](detail.prompt.md)");
    screen(&sandbox, a_detail, "[Home](home.prompt.md)");
    let check = sandbox.run(&["lint", "--json", "--fail-on-warning"]);
    assert_eq!(check.code, 0, "{check:?}");

    // Targeting a nested surface screen with repeated slashes on CLI terminates cleanly.
    let slash_check = sandbox.run(&[
        "lint",
        "prompts/v2//surface_a/home.prompt.md",
        "--json",
        "--fail-on-warning",
    ]);
    assert_eq!(slash_check.code, 0, "{slash_check:?}");

    // Adding an unlinked screen inside surface_a STILL warns inside surface_a only.
    let a_orphan = "prompts/v2/surface_a/orphan.prompt.md";
    screen(&sandbox, a_orphan, "Unlinked screen.");
    let doc = sandbox.run(&["lint", "--json"]).json();
    assert!(
        has_finding(&doc, "ui-unreachable-screen", a_orphan),
        "{doc:#}"
    );
    assert!(!has_finding(&doc, "ui-dead-end-screen", b_home), "{doc:#}");
    assert!(
        !has_finding(&doc, "ui-unreachable-screen", b_home),
        "{doc:#}"
    );

    // 2. Non-home-stem nested surfaces configured via pdd.json `entries` (array & object) and `surfaces`.
    let multi = Sandbox::new();
    multi.init("main");
    let a_canvas = "prompts/v2/surface_a/canvas.prompt.md";
    let a_inspector = "prompts/v2/surface_a/inspector.prompt.md";
    let b_lobby = "prompts/v2/surface_b/lobby.prompt.md";
    screen(&multi, a_canvas, "[Inspector](inspector.prompt.md)");
    screen(&multi, a_inspector, "[Canvas](canvas.prompt.md)");
    screen(&multi, b_lobby, "Independent visitor screen.");

    for config in [
        json!({ "entries": [a_canvas, b_lobby] }),
        json!({ "entries": { "workspace": a_canvas, "visitor": b_lobby } }),
        json!({
            "entry": a_canvas,
            "surfaces": {
                "workspace": { "root": "prompts/v2/surface_a", "entry": a_canvas },
                "visitor": { "root": "prompts/v2/surface_b", "entry": b_lobby }
            }
        }),
        json!({ "surfaces": ["prompts/v2/surface_a", "prompts/v2/surface_b"] }),
    ] {
        multi.write_json("pdd.json", &config);
        let check = multi.run(&["lint", "--json", "--fail-on-warning"]);
        assert_eq!(check.code, 0, "config={config}\n{check:?}");
    }

    // Intra-surface dead end is STILL caught even with explicit `surfaces`.
    let b_dead = "prompts/v2/surface_b/dead.prompt.md";
    screen(&multi, b_lobby, "[Dead](dead.prompt.md)");
    screen(&multi, b_dead, "No way back.");
    let doc = multi.run(&["lint", "--json"]).json();
    assert!(has_finding(&doc, "ui-dead-end-screen", b_dead), "{doc:#}");
    assert!(
        !has_finding(&doc, "ui-unreachable-screen", a_canvas),
        "{doc:#}"
    );

    // Malformed `entries` or traversal in `surfaces` fails closed with pdd-config-invalid.
    multi.write_json(
        "pdd.json",
        &json!({ "surfaces": { "bad": { "root": "../escape" } } }),
    );
    let bad = multi.run(&["lint", "--json"]);
    assert_eq!(bad.code, 1, "{bad:?}");
    assert!(has_finding(&bad.json(), "pdd-config-invalid", "pdd.json"));
}

#[test]
fn unlinked_non_home_subfolder_and_cross_linked_subfolders_keep_catching_defects() {
    let sandbox = Sandbox::new();
    sandbox.init("main");
    screen(
        &sandbox,
        "prompts/app/tabs/home.prompt.md",
        "[List](list.prompt.md)",
    );
    screen(
        &sandbox,
        "prompts/app/tabs/list.prompt.md",
        "[Home](home.prompt.md)",
    );
    let modal = "prompts/app/modals/confirm.prompt.md";
    screen(&sandbox, modal, "Forgotten modal.");

    screen(
        &sandbox,
        "prompts/flow/tabs/home.prompt.md",
        "[Settings](../settings/index.prompt.md)",
    );
    let dead = "prompts/flow/settings/index.prompt.md";
    screen(&sandbox, dead, "Missing return link.");

    let doc = sandbox.run(&["lint", "--json"]).json();
    assert!(has_finding(&doc, "ui-unreachable-screen", modal), "{doc:#}");
    assert!(has_finding(&doc, "ui-dead-end-screen", dead), "{doc:#}");
}
