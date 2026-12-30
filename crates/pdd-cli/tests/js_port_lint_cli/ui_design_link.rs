use super::*;

const VALID_SVG: &str = "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 390 844\" width=\"390\" height=\"844\">\n  <rect width=\"390\" height=\"844\" fill=\"#FFFFFF\"/>\n</svg>\n";

const DESIGN_MD: &str =
    "# Design tokens\n\n- Palette: `#111827`, `#FFFFFF`, `#2563EB`.\n- Spacing: 8pt grid.\n";

fn screen_prompt(svg_rel: &str, deps: &str) -> String {
    format!(
        "# Screen\n\nShows the screen.\n\n## Appearance\n\nFidelity: Relational.\n\n![Screen]({svg_rel})\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Controls\n\n| Control | Tag#id | Takes | Returns | Calls |\n|---|---|---|---|---|\n| Start | `button#start` | `click` | `state.started` | — |\n\n## Dependencies\n\n{deps}\n\n</details>\n\n## Opening\n\nSam opens the screen.\n"
    )
}

#[test]
fn ui_missing_design_link_warns_and_honors_fail_on_warning() {
    let s = Sandbox::new();
    s.write("product/design.md", DESIGN_MD);
    s.write("prompts/views/home__main.ui.svg", VALID_SVG);
    s.write(
        "prompts/home.prompt.md",
        &screen_prompt("views/home__main.ui.svg", "None."),
    );
    s.init("main");
    s.commit("init");

    let out = s.run(&["lint", "--json"]);
    assert_eq!(out.code, 0, "{out:?}");
    let doc = out.json();
    assert_eq!(doc["ok"], true, "{out:?}");
    assert_eq!(doc["problems"], json!([]), "{out:?}");
    assert!(
        has_finding(&doc, "ui-missing-design-link", "prompts/home.prompt.md"),
        "{out:?}"
    );
    let finding = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["code"] == "ui-missing-design-link")
        .unwrap();
    assert_eq!(finding["severity"], "warn");
    assert_eq!(finding["line"], 9);
    assert!(
        finding["formatted"]
            .as_str()
            .unwrap()
            .contains("[Design](../product/design.md)"),
        "{finding}"
    );

    let strict = s.run(&["lint", "--fail-on-warning"]);
    assert_eq!(strict.code, 1, "{strict:?}");
    assert!(
        strict.stdout.contains("[ui-missing-design-link]"),
        "{strict:?}"
    );
}

#[test]
fn ui_design_link_passes_for_relative_nested_non_ui_and_absent_design_doc() {
    // 1. Prompt with [Design](../product/design.md) in ## Dependencies -> 0 warnings, 0 errors.
    let s = Sandbox::new();
    s.write("product/design.md", DESIGN_MD);
    s.write("prompts/views/home__main.ui.svg", VALID_SVG);
    s.write(
        "prompts/home.prompt.md",
        &screen_prompt(
            "views/home__main.ui.svg",
            "- [Design](../product/design.md)",
        ),
    );
    // 2. Nested prompt with [Design](../../product/design.md#design-tokens) -> 0 warnings.
    s.write(
        "prompts/phone/views/inbox.ui.svg",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 390 844\" width=\"390\" height=\"844\">\n  <rect width=\"390\" height=\"844\" fill=\"#F9FAFB\"/>\n  <text x=\"16\" y=\"40\">Inbox</text>\n</svg>\n",
    );
    s.write(
        "prompts/phone/inbox.prompt.md",
        &screen_prompt(
            "views/inbox.ui.svg",
            "- [Design](../../product/design.md#design-tokens)",
        ),
    );
    // 3. Non-UI prompt without .ui.svg when product/design.md exists -> 0 warnings.
    s.write(
        "prompts/billing.prompt.md",
        "# Billing\n\nComputes totals in cents.\n\n## Dependencies\n\nNone.\n",
    );
    s.init("main");
    s.commit("init");

    let out = s.run(&["lint", "--fail-on-warning", "--json"]);
    assert_eq!(out.code, 0, "{out:?}");
    let doc = out.json();
    assert_eq!(doc["problems"], json!([]), "{out:?}");
    assert_eq!(doc["warnings"], json!([]), "{out:?}");

    // 4. Screen prompt with .ui.svg when product/design.md does NOT exist -> 0 warnings.
    let s2 = Sandbox::new();
    s2.write("prompts/views/home__main.ui.svg", VALID_SVG);
    s2.write(
        "prompts/home.prompt.md",
        &screen_prompt("views/home__main.ui.svg", "None."),
    );
    s2.init("main");
    s2.commit("init");

    let out2 = s2.run(&["lint", "--fail-on-warning", "--json"]);
    assert_eq!(out2.code, 0, "{out2:?}");
    assert_eq!(out2.json()["warnings"], json!([]), "{out2:?}");
}

#[test]
fn ui_missing_design_link_fires_under_lint_diff_when_only_prompt_changes() {
    let s = Sandbox::new();
    s.write("product/design.md", DESIGN_MD);
    s.write("prompts/views/home__main.ui.svg", VALID_SVG);
    s.write(
        "prompts/home.prompt.md",
        &screen_prompt(
            "views/home__main.ui.svg",
            "- [Design](../product/design.md)",
        ),
    );
    s.init("main");
    s.commit("base with design doc");

    // Drop the design link in the working tree while product/design.md is untouched.
    s.write(
        "prompts/home.prompt.md",
        &screen_prompt("views/home__main.ui.svg", "None."),
    );
    let out = s.run(&["lint", "--diff", "main", "--fail-on-warning", "--json"]);
    assert_eq!(out.code, 1, "{out:?}");
    assert!(
        has_finding(
            &out.json(),
            "ui-missing-design-link",
            "prompts/home.prompt.md"
        ),
        "{out:?}"
    );
}
