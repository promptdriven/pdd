use super::*;

fn drawable_order_prompt() -> &'static str {
    concat!(
        "# Order\n\n",
        "Records customer orders.\n\n",
        "Prevents duplicate orders from reaching fulfillment.\n\n",
        "**In short**\n",
        "- Starts when a clerk places an order.\n",
        "- Limits: 1 to 10 items.\n",
        "- When it says no: returns `duplicate_order`.\n\n",
        "![Inputs, outputs and dependencies of order](../.pdd/cards/order.prompt.svg)\n\n",
        "<details>\n",
        "<summary>Inputs, outputs &amp; dependencies</summary>\n\n",
        "## Interface\n\n",
        "| Operation | Takes | Returns | Errors |\n",
        "|---|---|---|---|\n",
        "| `place_order` | `{ id: text }` | `{ ok: bool }` | `duplicate_order` |\n\n",
        "</details>\n",
    )
}

#[test]
fn lint_fix_syncs_missing_and_stale_prompt_cards_and_is_idempotent() {
    let s = Sandbox::new();
    s.write("prompts/order.prompt.md", drawable_order_prompt());
    s.init("main");
    s.commit("prompt with missing card");

    // Before --fix: plain lint warns prompt-card-missing and --fail-on-warning exits 1.
    let before = s.run(&["lint", "--local", "--fail-on-warning", "--json"]);
    assert_eq!(before.code, 1, "{before:?}");
    let before_doc = before.json();
    assert!(before_doc.get("fixes_applied").is_none(), "{before_doc}");
    assert!(
        has_finding(
            &before_doc,
            "prompt-card-missing",
            "prompts/order.prompt.md"
        ),
        "{before_doc}"
    );
    assert!(!s.repo.join(".pdd/cards/order.prompt.svg").exists());

    // After --fix: regenerates card, reports prompt-card-sync, and exits 0.
    let after = s.run(&["lint", "--local", "--fix", "--fail-on-warning", "--json"]);
    assert_eq!(after.code, 0, "{after:?}");
    let after_doc = after.json();
    assert_eq!(after_doc["ok"], true, "{after_doc}");
    assert_eq!(after_doc["exit_code"], 0, "{after_doc}");
    assert_eq!(after_doc["problems"], json!([]), "{after_doc}");
    assert_eq!(after_doc["warnings"], json!([]), "{after_doc}");
    let fixes = after_doc["fixes_applied"]
        .as_array()
        .expect("fixes_applied array");
    assert!(
        fixes
            .iter()
            .any(|f| f["code"] == "prompt-card-sync" && f["path"] == ".pdd/cards/order.prompt.svg"),
        "{after_doc}"
    );
    assert!(s.repo.join(".pdd/cards/order.prompt.svg").is_file());

    // `pdd draw --check` agrees the generated card is valid and fresh.
    let draw_check = s.run(&["draw", "--check"]);
    assert_eq!(draw_check.code, 0, "{draw_check:?}");

    // Stale card is also synced back to fresh.
    s.write(".pdd/cards/order.prompt.svg", "<svg>stale</svg>\n");
    let stale_check = s.run(&["draw", "--check"]);
    assert_eq!(stale_check.code, 1, "{stale_check:?}");
    let sync_stale = s.run(&["lint", "--fix", "--json"]);
    assert_eq!(sync_stale.code, 0, "{sync_stale:?}");
    assert!(
        sync_stale.json()["fixes_applied"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "prompt-card-sync"),
        "{sync_stale:?}"
    );
    assert_eq!(s.run(&["draw", "--check"]).code, 0);

    // Second run on a clean repo is idempotent (0 fixes).
    let second = s.run(&["lint", "--fix", "--json"]);
    assert_eq!(second.code, 0, "{second:?}");
    assert_eq!(second.json()["fixes_applied"], json!([]), "{second:?}");
}

#[test]
fn lint_fix_adds_ui_design_link_and_normalizes_mechanical_links() {
    let s = Sandbox::new();
    s.write(
        "product/design.md",
        "# Design\n\nPalette: #111827, #2563eb.\n",
    );
    s.write(
        "contracts/orders.md",
        "# Orders\n\n## Order\n\n| Field | Type | Req | Rules |\n|---|---|---|---|\n| id | text | yes | Unique id |\n",
    );
    s.write(
        "prompts/views/home.ui.svg",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 800 600\"></svg>\n",
    );
    s.write(
        "prompts/home.prompt.md",
        concat!(
            "# Home\n\n",
            "Displays the main screen.\n\n",
            "Keeps controls consistent across sessions.\n\n",
            "**In short**\n",
            "- Starts when a person opens the screen.\n",
            "- Limits: 1 screen state.\n",
            "- When it says no: shows an inline error.\n\n",
            "![Home](./views/home.ui.svg)\n\n",
            "<details>\n",
            "<summary>Inputs, outputs &amp; dependencies</summary>\n\n",
            "## Controls\n\n",
            "| Control | Takes | Returns |\n",
            "|---|---|---|\n",
            "| `Refresh` | `{}` | `{ ok: bool }` |\n\n",
            "## Dependencies\n\n",
            "- [Order](../contracts/Orders.md#order)\n",
            "- [Root](contracts/orders.md#order)\n\n",
            "</details>",
        ),
    );
    s.init("main");
    s.commit("ui prompt with mechanical link issues");

    // Before --fix: fails on case-mismatch & repo-root broken dependency links.
    let before = s.run(&["lint", "--local", "--json"]);
    assert_eq!(before.code, 1, "{before:?}");
    let before_doc = before.json();
    assert!(
        has_finding(
            &before_doc,
            "broken-dependency-link",
            "prompts/home.prompt.md"
        ),
        "{before_doc}"
    );

    // After --fix: repairs links, inserts product/design.md, adds newline, syncs card, exits 0.
    let after = s.run(&["lint", "--local", "--fix", "--fail-on-warning", "--json"]);
    assert_eq!(after.code, 0, "{after:?}");
    let doc = after.json();
    assert_eq!(doc["ok"], true, "{doc}");
    assert_eq!(doc["problems"], json!([]), "{doc}");
    assert_eq!(doc["warnings"], json!([]), "{doc}");

    let codes: Vec<&str> = doc["fixes_applied"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|v| v["code"].as_str())
        .collect();
    assert!(codes.contains(&"ui-design-link"), "{doc}");
    assert!(codes.contains(&"link-case-fix"), "{doc}");
    assert!(codes.contains(&"relative-link-fix"), "{doc}");
    assert!(codes.contains(&"link-path-normalize"), "{doc}");
    assert!(codes.contains(&"trailing-newline"), "{doc}");
    assert!(codes.contains(&"prompt-card-sync"), "{doc}");

    let updated = fs::read_to_string(s.repo.join("prompts/home.prompt.md")).unwrap();
    assert!(updated.contains("![Home](views/home.ui.svg)"), "{updated}");
    assert!(
        updated.contains("- [Order](../contracts/orders.md#order)"),
        "{updated}"
    );
    assert!(
        updated.contains("- [Root](../contracts/orders.md#order)"),
        "{updated}"
    );
    assert!(
        updated.contains("- [product/design.md](../product/design.md)"),
        "{updated}"
    );
    assert!(updated.ends_with('\n'), "{updated}");
    assert_eq!(s.run(&["draw", "--check"]).code, 0);

    // Text output prints Fixed: lines cleanly when applying fixes.
    s.write(".pdd/cards/home.prompt.svg", "<svg>stale</svg>\n");
    let text_run = s.run(&["lint", "--fix"]);
    assert_eq!(text_run.code, 0, "{text_run:?}");
    assert!(
        text_run
            .stdout
            .contains("Fixed: .pdd/cards/home.prompt.svg [prompt-card-sync]"),
        "{text_run:?}"
    );
    assert!(text_run.stdout.contains("Lint OK:"), "{text_run:?}");
}

#[test]
fn lint_fix_preserves_semantic_errors_and_never_weakens_rules() {
    let s = Sandbox::new();
    s.write(
        "contracts/orders.md",
        "# Orders\n\n## Order\n\n| Field | Type | Req | Rules |\n|---|---|---|---|\n| id | text | yes | Unique |\n",
    );
    let broken_prompt = concat!(
        "# Broken\n\n",
        "Tests semantic failures.\n\n",
        "Keeps rules strict.\n\n",
        "**In short**\n",
        "- Starts on call.\n",
        "- Limits: none.\n",
        "- When it says no: errors.\n\n",
        "<details>\n",
        "<summary>Inputs, outputs &amp; dependencies</summary>\n\n",
        "## Interface\n\n",
        "| Operation | Takes | Returns |\n",
        "|---|---|---|\n",
        "| `check` | `{}` | `{ ok: bool }` |\n\n",
        "## Dependencies\n\n",
        "- [MissingAnchor](../contracts/orders.md#does-not-exist)\n",
        "- [MissingFile](../contracts/nope.md#x)\n\n",
        "</details>\n",
    );
    s.write("prompts/broken.prompt.md", broken_prompt);
    s.write("prompts/bad.ui.svg", "<svg");
    s.write("user_stories/bad.md", "# No criteria\n\nJust prose.\n");
    s.write_json(
        "tests/bad.json",
        &json!({
            "entry_path": "prompts/broken.prompt.md",
            "steps": [{"id": "s1", "op": "check", "input": {}}]
        }),
    );
    s.init("main");
    s.commit("semantic defects");

    let out = s.run(&["lint", "--local", "--fix", "--json"]);
    assert_eq!(out.code, 1, "{out:?}");
    let doc = out.json();
    assert_eq!(doc["ok"], false, "{doc}");
    assert!(
        has_finding(&doc, "contract-anchor-missing", "prompts/broken.prompt.md"),
        "{doc}"
    );
    assert!(
        has_finding(&doc, "broken-dependency-link", "prompts/broken.prompt.md"),
        "{doc}"
    );
    assert!(
        has_finding(&doc, "svg-invalid-xml", "prompts/bad.ui.svg"),
        "{doc}"
    );
    assert!(
        has_finding(&doc, "story-missing-criteria", "user_stories/bad.md"),
        "{doc}"
    );
    let prompt_after = fs::read_to_string(s.repo.join("prompts/broken.prompt.md")).unwrap();
    assert!(prompt_after.contains("../contracts/orders.md#does-not-exist"));
    assert!(prompt_after.contains("../contracts/nope.md#x"));
}

#[test]
fn lint_fix_respects_explicit_targets_and_diff_scope() {
    let s = Sandbox::new();
    s.write("product/design.md", "# Design\n");
    s.write(
        "prompts/views/a.ui.svg",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 10 10\"></svg>\n",
    );
    s.write(
        "prompts/views/b.ui.svg",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 10 10\"></svg>\n",
    );
    s.write("prompts/a.prompt.md", "# A\n\n![A](./views/a.ui.svg)\n");
    s.write("prompts/b.prompt.md", "# B\n\n![B](./views/b.ui.svg)\n");
    s.init("main");
    s.commit("base");

    // Targeting only prompts/a.prompt.md must leave prompts/b.prompt.md untouched.
    let out = s.run(&["lint", "prompts/a.prompt.md", "--fix", "--json"]);
    assert_eq!(out.code, 0, "{out:?}");
    let a_after = fs::read_to_string(s.repo.join("prompts/a.prompt.md")).unwrap();
    let b_after = fs::read_to_string(s.repo.join("prompts/b.prompt.md")).unwrap();
    assert!(a_after.contains("![A](views/a.ui.svg)"), "{a_after}");
    assert!(
        a_after.contains("- [product/design.md](../product/design.md)"),
        "{a_after}"
    );
    assert_eq!(b_after, "# B\n\n![B](./views/b.ui.svg)\n");

    // Diff scope: commit base, modify only prompts/c.prompt.md on branch, run --diff main --fix.
    s.write(
        "prompts/views/c.ui.svg",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 10 10\"></svg>\n",
    );
    s.write("prompts/c.prompt.md", "# C\n\n![C](./views/c.ui.svg)\n");
    s.commit("add b and c");
    s.git(&["checkout", "-q", "-b", "feat"]);
    s.write(
        "prompts/c.prompt.md",
        "# C updated\n\n![C](./views/c.ui.svg)\n",
    );

    let diff_out = s.run(&["lint", "--diff", "main", "--fix", "--json"]);
    assert_eq!(diff_out.code, 0, "{diff_out:?}");
    let c_after = fs::read_to_string(s.repo.join("prompts/c.prompt.md")).unwrap();
    let b_still = fs::read_to_string(s.repo.join("prompts/b.prompt.md")).unwrap();
    assert!(c_after.contains("![C](views/c.ui.svg)"), "{c_after}");
    assert!(
        c_after.contains("- [product/design.md](../product/design.md)"),
        "{c_after}"
    );
    assert_eq!(b_still, "# B\n\n![B](./views/b.ui.svg)\n");
}

#[test]
fn lint_fix_rejects_incompatible_modes_and_documents_flag_in_help() {
    let s = Sandbox::new();
    s.write("prompts/a.prompt.md", "# A");
    s.init("main");
    s.commit("init");

    let help = s.run(&["lint", "--help"]);
    assert_eq!(help.code, 0, "{help:?}");
    assert!(help.stdout.contains("--fix"), "{help:?}");

    for args in [
        &["lint", "--remote", "--fix"][..],
        &["lint", "--graph", "--fix"][..],
        &["lint", "--ai", "--fix"][..],
    ] {
        let out = s.run(args);
        assert_eq!(out.code, 2, "{args:?}: {out:?}");
        assert!(out.stdout.is_empty(), "{args:?}: {out:?}");
        assert!(!out.stderr.is_empty(), "{args:?}: {out:?}");
    }
    // Incompatible flags must never mutate the prompt.
    assert_eq!(
        fs::read_to_string(s.repo.join("prompts/a.prompt.md")).unwrap(),
        "# A"
    );
}
