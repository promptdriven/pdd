//! CLI integration tests for `ui-missing-design-link` offline lint and runtime upload closure.

use super::{has_finding, strs, Sandbox};
use serde_json::json;

const VALID_UI_SVG: &str = "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 390 844\" width=\"390\" height=\"844\"><rect id=\"card\" x=\"16\" y=\"16\" width=\"358\" height=\"120\"/><text x=\"32\" y=\"64\">Inbox</text></svg>\n";

const DESIGN_DOC: &str = concat!(
    "# Design tokens\n\n",
    "- **Canvas & surfaces:** page `#F8FAFC`, card `#FFFFFF`, border `1px solid #E2E8F0`\n",
    "- **Text hierarchy:** primary `#0F172A`, secondary `#475569`, muted `#64748B`\n",
    "- **Accent & status:** primary `#2563EB`, error `#B91C1C`\n",
);

fn screen_prompt(deps_block: &str) -> String {
    format!(
        concat!(
            "# Inbox\n\n",
            "Shows incoming messages on one screen.\n\n",
            "Missing design tokens cause mismatched spacing and colors.\n\n",
            "**In short**\n",
            "- Starts when Sam opens the inbox.\n",
            "- Limits: 1 screen with 1 refresh button.\n",
            "- When it fails: shows an error banner.\n\n",
            "## Appearance\n\n",
            "Fidelity: Relational\n\n",
            "![Inbox view](views/inbox.ui.svg)\n\n",
            "<details>\n",
            "<summary>Inputs, outputs &amp; dependencies</summary>\n\n",
            "## Controls\n\n",
            "| Control | Tag#id | Takes | Returns | Calls |\n",
            "|---|---|---|---|---|\n",
            "| Refresh | `button#refresh` | `click` | `state.count` | — |\n\n",
            "## Screen state\n\n",
            "| Field | First value | What the person sees |\n",
            "|---|---|---|\n",
            "| `state.count` | `0` | `0 messages` |\n",
            "{deps_block}\n",
            "</details>\n\n",
            "## Opening the inbox\n\n",
            "Sam opens the inbox and sees `0 messages`. **Tapping Refresh updates the count.**\n",
        ),
        deps_block = deps_block
    )
}

fn write_screen_story_and_test(s: &Sandbox, entry_path: &str) {
    s.write(
        "user_stories/open-inbox.md",
        concat!(
            "# Open the inbox\n\n",
            "As Sam checking messages, I want to open the inbox screen, so that I see the message count.\n\n",
            "## Acceptance criteria\n\n",
            "1. **open-count** Opening the inbox shows `0 messages` and a Refresh button.\n",
        ),
    );
    s.write_json(
        "tests/open-inbox.json",
        &json!({
            "entry_path": entry_path,
            "steps": [
                {
                    "id": "open",
                    "op": "render",
                    "input": { "state": {} },
                    "checks": {
                        "open-count": [
                            ["html_exists", "button#refresh"],
                            ["result", "/state/count", "=", 0]
                        ]
                    }
                }
            ]
        }),
    );
}

fn uploaded_paths(out: &super::Out) -> Vec<String> {
    let doc = out.json();
    let mut paths = Vec::new();
    if let Some(arr) = doc["files"].as_array() {
        for item in arr {
            if let Some(p) = item.as_str() {
                paths.push(p.to_string());
            } else if let Some(p) = item["path"].as_str() {
                paths.push(p.to_string());
            }
        }
    }
    paths
}

#[test]
fn cli_ui_missing_design_link_warns_fails_on_warning_and_gates_upload_closure() {
    let s = Sandbox::new();
    s.init("main");
    s.write("product/design.md", DESIGN_DOC);
    s.write("prompts/views/inbox.ui.svg", VALID_UI_SVG);
    s.write("prompts/inbox.prompt.md", &screen_prompt(""));
    write_screen_story_and_test(&s, "prompts/inbox.prompt.md");
    s.commit("init");

    // 1. Missing link -> advisory warning with exact line & relative fix; --fail-on-warning exits 1.
    let out = s.run(&["lint", "--json"]);
    assert_eq!(out.code, 0, "{out:?}");
    let doc = out.json();
    assert!(
        has_finding(&doc, "ui-missing-design-link", "prompts/inbox.prompt.md"),
        "{doc}"
    );
    let finding = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["code"] == "ui-missing-design-link")
        .unwrap();
    assert_eq!(finding["severity"], "warn");
    assert_eq!(finding["line"], 16);
    assert!(
        finding["message"]
            .as_str()
            .unwrap_or("")
            .contains("[Design](../product/design.md)"),
        "{finding}"
    );
    assert!(
        finding["formatted"]
            .as_str()
            .unwrap_or("")
            .contains("[Design](../product/design.md)"),
        "{finding}"
    );

    let fail_warn = s.run(&["lint", "--fail-on-warning", "--json"]);
    assert_eq!(fail_warn.code, 1, "{fail_warn:?}");

    // Without the dependency link, runtime upload closure omits product/design.md.
    let files_before = s.run(&["test", "--files", "--json"]);
    assert_eq!(files_before.code, 0, "{files_before:?}");
    let before_paths = uploaded_paths(&files_before);
    assert!(
        !before_paths.iter().any(|p| p == "product/design.md"),
        "expected product/design.md omitted before linking: {before_paths:?}"
    );

    // 2. Add `- [Design](../product/design.md)` under ## Dependencies -> 0 errors, 0 warnings,
    // and runtime upload closure includes product/design.md.
    s.write(
        "prompts/inbox.prompt.md",
        &screen_prompt("\n## Dependencies\n\n- [Design](../product/design.md)\n"),
    );

    let clean = s.run(&["lint", "--fail-on-warning", "--json"]);
    assert_eq!(clean.code, 0, "{clean:?}");
    let clean_doc = clean.json();
    assert_eq!(strs(&clean_doc["problems"]).len(), 0, "{clean_doc}");
    assert_eq!(strs(&clean_doc["warnings"]).len(), 0, "{clean_doc}");

    let files_after = s.run(&["test", "--files", "--json"]);
    assert_eq!(files_after.code, 0, "{files_after:?}");
    let after_paths = uploaded_paths(&files_after);
    assert!(
        after_paths.iter().any(|p| p == "product/design.md"),
        "expected product/design.md included after linking: {after_paths:?}"
    );
}

#[test]
fn cli_multi_part_repo_linking_product_design_md_has_zero_boundary_or_dependency_errors() {
    let s = Sandbox::new();
    s.init("main");
    s.write("product/design.md", DESIGN_DOC);
    s.write(
        "product/map.md",
        concat!(
            "# Orders: map\n\n",
            "Sentence: \"Send coffee orders from phone to server.\"\n",
            "Size: small (1 CORE Story, 2 parts)\n\n",
            "## Parts\n\n",
            "| Part | Folder | What it is |\n",
            "|---|---|---|\n",
            "| phone | prompts/phone | Customer screen |\n",
            "| server | prompts/server | Order API |\n",
        ),
    );
    s.write(
        "product/plan.md",
        concat!(
            "# Orders: plan\n\n",
            "## Boundaries\n\n",
            "| From | To | What crosses | Contract |\n",
            "|---|---|---|---|\n",
            "| phone | server | Order requests | [Order](../contracts/orders.md#order) |\n\n",
            "## Prompts\n\n",
            "- `prompts/phone/inbox.prompt.md`\n",
            "- `prompts/server/orders.prompt.md`\n",
        ),
    );
    s.write(
        "contracts/orders.md",
        concat!(
            "# Orders contract\n\n",
            "Owner: server-1\n\n",
            "## Records\n\n",
            "### Order\n",
            "Writer: server. One order.\n\n",
            "| Field | Type | Req | Rules |\n",
            "|---|---|---|---|\n",
            "| id | text | yes | Order id. |\n",
        ),
    );
    s.write(
        "prompts/server/orders.prompt.md",
        concat!(
            "# Orders server\n\n",
            "Accepts customer orders.\n\n",
            "<details>\n",
            "<summary>Inputs, outputs &amp; dependencies</summary>\n\n",
            "## Interface\n\n",
            "| Operation | Takes | Returns | Errors | Calls |\n",
            "|---|---|---|---|---|\n",
            "| `list` | `{}` | `{ items: text[] }` | — | — |\n\n",
            "## Dependencies\n\n",
            "- [Order](../../contracts/orders.md#order)\n\n",
            "</details>\n\n",
            "## Listing orders\n\n",
            "### `list`\n\n",
            "**Returns saved order ids.**\n",
        ),
    );
    s.write("prompts/phone/views/inbox.ui.svg", VALID_UI_SVG);
    s.write(
        "prompts/phone/inbox.prompt.md",
        &screen_prompt("\n## Dependencies\n\n- [Order](../../contracts/orders.md#order)\n"),
    );
    write_screen_story_and_test(&s, "prompts/phone/inbox.prompt.md");
    s.commit("init");

    // Before adding product/design.md link -> warns with exact ../../product/design.md suggestion.
    let warn_out = s.run(&["lint", "--json"]);
    assert_eq!(warn_out.code, 0, "{warn_out:?}");
    let warn_doc = warn_out.json();
    let finding = warn_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["code"] == "ui-missing-design-link")
        .expect("expected ui-missing-design-link warning");
    assert_eq!(finding["path"], "prompts/phone/inbox.prompt.md");
    assert!(
        finding["message"]
            .as_str()
            .unwrap_or("")
            .contains("[Design](../../product/design.md)"),
        "{finding}"
    );
    // Non-UI server prompt must not warn.
    assert!(
        !has_finding(
            &warn_doc,
            "ui-missing-design-link",
            "prompts/server/orders.prompt.md"
        ),
        "{warn_doc}"
    );

    // After adding [Design](../../product/design.md) -> 0 errors, 0 warnings, ZERO boundary or broken-link issues!
    s.write(
        "prompts/phone/inbox.prompt.md",
        &screen_prompt(
            "\n## Dependencies\n\n- [Design](../../product/design.md)\n- [Order](../../contracts/orders.md#order)\n",
        ),
    );
    let clean = s.run(&["lint", "--fail-on-warning", "--json"]);
    assert_eq!(clean.code, 0, "{clean:?}");
    let clean_doc = clean.json();
    assert_eq!(strs(&clean_doc["problems"]).len(), 0, "{clean_doc}");
    assert_eq!(strs(&clean_doc["warnings"]).len(), 0, "{clean_doc}");
    assert!(
        !has_finding(
            &clean_doc,
            "product-boundary-violation",
            "prompts/phone/inbox.prompt.md"
        ),
        "{clean_doc}"
    );
    assert!(
        !has_finding(
            &clean_doc,
            "broken-dependency-link",
            "prompts/phone/inbox.prompt.md"
        ),
        "{clean_doc}"
    );

    let files_after = s.run(&["test", "--files", "--json"]);
    assert_eq!(files_after.code, 0, "{files_after:?}");
    let after_paths = uploaded_paths(&files_after);
    assert!(
        after_paths.iter().any(|p| p == "product/design.md"),
        "expected product/design.md in multi-part upload closure: {after_paths:?}"
    );
}

#[test]
fn cli_ui_missing_design_link_respects_rule_config_and_zero_false_positives() {
    let s = Sandbox::new();
    s.init("main");
    s.write("prompts/views/inbox.ui.svg", VALID_UI_SVG);
    s.write("prompts/inbox.prompt.md", &screen_prompt(""));
    s.commit("init");

    // Without product/design.md -> zero warnings.
    let no_design = s.run(&["lint", "--fail-on-warning", "--json"]);
    assert_eq!(no_design.code, 0, "{no_design:?}");
    assert_eq!(strs(&no_design.json()["warnings"]).len(), 0);

    // Add product/design.md and promote ui-missing-design-link to error via pdd.json.
    s.write("product/design.md", DESIGN_DOC);
    s.write_json(
        "pdd.json",
        &json!({"lint": {"rules": {"ui-missing-design-link": "error"}}}),
    );
    let as_err = s.run(&["lint", "--json"]);
    assert_eq!(as_err.code, 1, "{as_err:?}");
    assert!(
        as_err.json()["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "ui-missing-design-link" && f["severity"] == "error"),
        "{as_err:?}"
    );

    // Turn rule off via pdd.json -> passes --fail-on-warning.
    s.write_json(
        "pdd.json",
        &json!({"lint": {"rules": {"ui-missing-design-link": "off"}}}),
    );
    let as_off = s.run(&["lint", "--fail-on-warning", "--json"]);
    assert_eq!(as_off.code, 0, "{as_off:?}");
    assert_eq!(strs(&as_off.json()["warnings"]).len(), 0);
}
