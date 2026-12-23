use super::*;

#[test]
fn cli_lint_warns_on_unlinked_boundary_and_seeded_only_root_ui_and_respects_fail_on_warning() {
    let s = Sandbox::new();
    s.write(
        "product/map.md",
        "# Shop: map\n\n## Parts\n\n| Part | Folder | What it is |\n|---|---|---|\n| web | prompts/web | User-facing web app |\n| api | prompts/api | Orders API |\n| billing | prompts/billing | Planned unbuilt slice |\n| transport | prompts/transport | Native HTTP transport |\n",
    );
    s.write(
        "product/plan.md",
        "# Shop: plan\n\n## Boundaries\n| From | To | What crosses | Contract |\n|---|---|---|---|\n| web | api | orders | contracts/orders.md |\n| web | billing | invoices | contracts/orders.md |\n| web | transport | sockets | contracts/orders.md |\n",
    );
    s.write(
        "contracts/orders.md",
        "# Orders\n\n## Records\n\n### Order\nWriter: api.\n",
    );
    s.write(
        "prompts/api/orders.prompt.md",
        "# Orders API\n\nCreates orders.\n\n## Dependencies\n\n- [Order](../../contracts/orders.md#order)\n",
    );
    s.write(
        "prompts/transport/http.prompt.md",
        "---\nkind: native-only\nreason: Owns live HTTP sockets.\n---\n# Transport\n\nServes HTTP.\n",
    );
    s.write(
        "prompts/web/home.prompt.md",
        "# Home screen\n\nShows orders.\n\n## Appearance\n\nFidelity: Relational\n\n![Home](views/home.ui.svg)\n\n## Controls\n\n| Control | Tag#id | Takes | Returns | Calls |\n|---|---|---|---|---|\n| Start | `button#start` | `click` | `state.phase` | — |\n\n## Dependencies\n\n- [Order](../../contracts/orders.md#order)\n- [Order detail](detail.prompt.md)\n",
    );
    s.write(
        "prompts/web/detail.prompt.md",
        "# Order detail screen\n\nShows one order.\n\n## Controls\n\n| Control | Tag#id | Takes | Returns | Calls |\n|---|---|---|---|---|\n| Back | `button#back` | `click` | `state.phase` | — |\n\n## Dependencies\n\n- [Order](../../contracts/orders.md#order)\n",
    );
    s.write(
        "prompts/web/views/home.ui.svg",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 390 844\" width=\"390\" height=\"844\"><text x=\"16\" y=\"40\">Start</text></svg>\n",
    );
    s.write(
        "user_stories/home.md",
        "# Home\n\nAs a shopper, I want to open Home, so that I see my orders.\n\n## Acceptance criteria\n\n1. **open-home** Opening Home shows the Start button.\n",
    );
    s.write_json(
        "tests/home.json",
        &json!({
            "entry_path": "prompts/web/home.prompt.md",
            "steps": [
                {
                    "id": "open-seeded",
                    "op": "render",
                    "input": {"state": {"session_id": "sess-1"}},
                    "checks": {"open-home": [["html_exists", "button#start"]]}
                }
            ]
        }),
    );
    s.write(
        "user_stories/detail.md",
        "# Detail\n\nAs a shopper, I want to open an order detail screen, so that I inspect it.\n\n## Acceptance criteria\n\n1. **open-detail** Opening order detail shows Back.\n",
    );
    s.write_json(
        "tests/detail.json",
        &json!({
            "entry_path": "prompts/web/detail.prompt.md",
            "steps": [
                {
                    "id": "open-detail-seeded",
                    "op": "render",
                    "input": {"state": {"order_id": "ord-1"}},
                    "checks": {"open-detail": [["html_exists", "button#back"]]}
                }
            ]
        }),
    );
    s.init("main");
    s.commit("broken wiring and seeded-only root UI");

    // 1. Plain `pdd lint --json` exits 0 with both advisory warnings (and zero warning on child detail or exempt parts).
    let plain = s.run(&["lint", "--json"]);
    assert_eq!(plain.code, 0, "{plain:?}");
    let doc = plain.json();
    assert_eq!(doc["ok"], true, "{doc}");
    assert_eq!(
        codes_at(&doc, "boundary-unlinked-prompts"),
        vec!["product/plan.md"],
        "{doc}"
    );
    assert_eq!(
        codes_at(&doc, "ui-missing-fresh-open"),
        vec!["prompts/web/home.prompt.md"],
        "{doc}"
    );

    // 2. `--fail-on-warning` exits 1 while warnings exist.
    let strict = s.run(&["lint", "--fail-on-warning", "--json"]);
    assert_eq!(strict.code, 1, "{strict:?}");
    assert_eq!(strict.json()["ok"], false, "{strict:?}");

    // 3. Fix both issues: link real sibling prompt + add fresh-open render step.
    s.write(
        "prompts/web/home.prompt.md",
        "# Home screen\n\nShows orders.\n\n## Appearance\n\nFidelity: Relational\n\n![Home](views/home.ui.svg)\n\n## Controls\n\n| Control | Tag#id | Takes | Returns | Calls |\n|---|---|---|---|---|\n| Start | `button#start` | `click` | `state.phase` | — |\n\n## Dependencies\n\n- [Order](../../contracts/orders.md#order)\n- [Orders API](../api/orders.prompt.md)\n- [Order detail](detail.prompt.md)\n",
    );
    s.write_json(
        "tests/home.json",
        &json!({
            "entry_path": "prompts/web/home.prompt.md",
            "steps": [
                {
                    "id": "open-fresh",
                    "op": "render",
                    "input": {"state": {}},
                    "checks": {"open-home": [["html_exists", "button#start"]]}
                }
            ]
        }),
    );

    let fixed = s.run(&["lint", "--fail-on-warning", "--json"]);
    assert_eq!(fixed.code, 0, "{fixed:?}");
    let fixed_doc = fixed.json();
    assert_eq!(fixed_doc["ok"], true, "{fixed_doc}");
    assert_eq!(fixed_doc["findings"], json!([]), "{fixed_doc}");
    assert_eq!(fixed_doc["warnings"], json!([]), "{fixed_doc}");
}
