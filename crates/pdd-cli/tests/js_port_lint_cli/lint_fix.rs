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

    // With --no-fix: read-only check leaves disk untouched and emits non-blocking Info excluded
    // from --fail-on-warning, while preserving per-file details in --json.
    let before = s.run(&["lint", "--local", "--no-fix", "--fail-on-warning", "--json"]);
    assert_eq!(before.code, 0, "{before:?}");
    let before_doc = before.json();
    assert!(before_doc.get("fixes_applied").is_none(), "{before_doc}");
    assert_eq!(before_doc["warnings"], json!([]), "{before_doc}");
    assert_eq!(
        before_doc["infos"],
        json!(["Info: 1 prompt card is missing/stale. Run pdd lint --fix. CI checks this."]),
        "{before_doc}"
    );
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

    // With --no-fix: fails read-only on case-mismatch & repo-root broken dependency links.
    let before = s.run(&["lint", "--local", "--no-fix", "--json"]);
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
    assert!(help.stdout.contains("--no-fix"), "{help:?}");

    for args in [
        &["lint", "--fix", "--no-fix"][..],
        &["lint", "--remote", "--fix"][..],
        &["lint", "--remote", "--no-fix"][..],
        &["lint", "--graph", "--fix"][..],
        &["lint", "--graph", "--no-fix"][..],
        &["lint", "--ai", "--fix"][..],
        &["lint", "--ai", "--no-fix"][..],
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

#[test]
fn prompt_cards_collapse_missing_and_stale_to_one_info_line_and_suppress_for_slice_workers() {
    let s = Sandbox::new();
    s.write(
        "prompts/alpha.prompt.md",
        &drawable_order_prompt().replace("order.prompt.svg", "alpha.prompt.svg"),
    );
    s.write(
        "prompts/beta.prompt.md",
        &drawable_order_prompt().replace("order.prompt.svg", "beta.prompt.svg"),
    );
    s.init("main");
    s.commit("two drawable prompts");

    // Generate cards, then delete alpha's card and make beta's card stale.
    assert_eq!(s.run(&["draw"]).code, 0);
    fs::remove_file(s.repo.join(".pdd/cards/alpha.prompt.svg")).unwrap();
    s.write(".pdd/cards/beta.prompt.svg", "<svg>stale</svg>\n");

    // 1. Read-only local `pdd lint --no-fix --fail-on-warning` writes 0 files, exits 0 with 1 collapsed Info summary line and 0 warnings.
    let plain = s.run(&["lint", "--no-fix", "--fail-on-warning"]);
    assert_eq!(plain.code, 0, "{plain:?}");
    let summary_lines: Vec<&str> = plain
        .stdout
        .lines()
        .filter(|l| {
            l.contains("prompt cards are missing/stale. Run pdd lint --fix. CI checks this.")
        })
        .collect();
    assert_eq!(
        summary_lines,
        vec!["Info: 2 prompt cards are missing/stale. Run pdd lint --fix. CI checks this."],
        "{plain:?}"
    );
    assert!(
        !plain.stdout.contains("[prompt-card-missing]")
            && !plain.stdout.contains("[prompt-card-stale]"),
        "plain output must not spam per-file card lines: {plain:?}"
    );
    assert!(
        plain.stdout.contains("(0 errors, 0 warnings, 1 info)"),
        "{plain:?}"
    );

    // 2. `--no-fix --json` preserves full per-file details (`prompt-card-missing` + `prompt-card-stale`) at `info` severity without touching disk.
    let json_run = s.run(&["lint", "--no-fix", "--fail-on-warning", "--json"]);
    assert_eq!(json_run.code, 0, "{json_run:?}");
    let doc = json_run.json();
    assert_eq!(doc["ok"], json!(true), "{doc:#}");
    assert_eq!(doc["warnings"], json!([]), "{doc:#}");
    assert_eq!(
        doc["infos"],
        json!(["Info: 2 prompt cards are missing/stale. Run pdd lint --fix. CI checks this."]),
        "{doc:#}"
    );
    let findings = doc["findings"].as_array().unwrap();
    assert_eq!(findings.len(), 2, "{doc:#}");
    assert!(
        findings
            .iter()
            .any(|f| f["path"] == "prompts/alpha.prompt.md"
                && f["code"] == "prompt-card-missing"
                && f["severity"] == "info"),
        "{doc:#}"
    );
    assert!(
        findings
            .iter()
            .any(|f| f["path"] == "prompts/beta.prompt.md"
                && f["code"] == "prompt-card-stale"
                && f["severity"] == "info"),
        "{doc:#}"
    );

    // 3. Scoped slice worker (product/plan.md ## Runs with Owns) suppresses card drift completely.
    s.write(
        "product/plan.md",
        "# App: plan\n\n## Runs\n\n| Run | Part | Slice | Stories | Needs | Owns |\n|---|---|---|---|---|---|\n| R1-alpha | alpha | Alpha | S01 | — | prompts/alpha.prompt.md |\n",
    );
    let scoped_worker = s.run(&[
        "lint",
        "prompts/alpha.prompt.md",
        "--fail-on-warning",
        "--json",
    ]);
    assert_eq!(scoped_worker.code, 0, "{scoped_worker:?}");
    let sw_doc = scoped_worker.json();
    assert!(sw_doc.get("infos").is_none(), "{sw_doc:#}");
    assert_eq!(sw_doc["findings"], json!([]), "{sw_doc:#}");

    // 4. Full-repo coordinator read-only lint (`--no-fix`) in the same multi-slice repo STILL surfaces the 1-line Info summary!
    let coord = s.run(&["lint", "--no-fix", "--fail-on-warning", "--json"]);
    assert_eq!(coord.code, 0, "{coord:?}");
    let coord_doc = coord.json();
    assert_eq!(
        coord_doc["infos"],
        json!(["Info: 2 prompt cards are missing/stale. Run pdd lint --fix. CI checks this."]),
        "{coord_doc:#}"
    );

    // 5. Explicit `pdd.json` rule promotion to `"warn"` still honors `--fail-on-warning`
    // while keeping non-promoted stale cards in the 1-line Info summary.
    s.write_json(
        "pdd.json",
        &json!({"lint": {"rules": {"prompt-card-missing": "warn"}}}),
    );
    let promoted = s.run(&["lint", "--no-fix", "--fail-on-warning", "--json"]);
    assert_eq!(promoted.code, 1, "{promoted:?}");
    let promo_doc = promoted.json();
    assert_eq!(
        promo_doc["warnings"].as_array().unwrap().len(),
        1,
        "{promo_doc:#}"
    );
    assert_eq!(
        promo_doc["infos"],
        json!(["Info: 1 prompt card is missing/stale. Run pdd lint --fix. CI checks this."]),
        "{promo_doc:#}"
    );
    let promo_findings = promo_doc["findings"].as_array().unwrap();
    assert!(
        promo_findings
            .iter()
            .any(|f| f["path"] == "prompts/alpha.prompt.md"
                && f["code"] == "prompt-card-missing"
                && f["severity"] == "warn"),
        "{promo_doc:#}"
    );
    assert!(
        promo_findings
            .iter()
            .any(|f| f["path"] == "prompts/beta.prompt.md"
                && f["code"] == "prompt-card-stale"
                && f["severity"] == "info"),
        "{promo_doc:#}"
    );

    // 6. Explicit `"off"` / `"error"` overrides on card rules + `"info"` on a non-card rule (`slice-overloaded`).
    s.write(
        "product/plan.md",
        "# App: plan

## Runs

| Run | Part | Slice | Stories | Needs | Owns |
|---|---|---|---|---|---|
| R1-alpha | alpha | Alpha | S01, S02, S03, S04, S05, S06 | — | prompts/alpha.prompt.md |
",
    );
    s.write_json(
        "pdd.json",
        &json!({
            "lint": {
                "rules": {
                    "prompt-card-missing": "off",
                    "prompt-card-stale": "error",
                    "slice-overloaded": "info"
                }
            }
        }),
    );
    let err_run = s.run(&["lint", "--no-fix", "--json"]);
    assert_eq!(err_run.code, 1, "{err_run:?}");
    let edoc = err_run.json();
    assert!(
        !edoc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "prompt-card-missing"),
        "off rule must be suppressed: {edoc:#}"
    );
    assert!(
        edoc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "prompt-card-stale" && f["severity"] == "error"),
        "error override must escalate severity: {edoc:#}"
    );
    assert!(
        edoc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "slice-overloaded" && f["severity"] == "info"),
        "non-card rule info override must emit info severity: {edoc:#}"
    );

    // 7. Scoped `--diff` in a planned repo suppresses card drift for slice workers.
    s.write_json("pdd.json", &json!({}));
    s.write(
        "product/plan.md",
        "# App: plan\n\n## Runs\n\n| Run | Part | Slice | Stories | Needs | Owns |\n|---|---|---|---|---|---|\n| R1-alpha | alpha | Alpha | S01 | — | prompts/alpha.prompt.md |\n",
    );
    s.commit("commit plan and card drift");
    s.write(
        "prompts/alpha.prompt.md",
        &format!(
            "{}\n",
            drawable_order_prompt().replace("order.prompt.svg", "alpha.prompt.svg")
        ),
    );
    let diff_worker = s.run(&["lint", "--diff", "HEAD", "--fail-on-warning", "--json"]);
    assert_eq!(diff_worker.code, 0, "{diff_worker:?}");
    let dw_doc = diff_worker.json();
    assert!(dw_doc.get("infos").is_none(), "{dw_doc:#}");
    assert!(
        !dw_doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "prompt-card-missing" || f["code"] == "prompt-card-stale"),
        "{dw_doc:#}"
    );
}

#[test]
fn prompt_cards_fresh_repo_distinct_counting_and_slice_worker_fix_guard() {
    // 1. Fresh repo with drawable prompt, NO `.pdd/cards/` dir and NO `.prompt.svg` link:
    // ordinary local lint still detects the missing card via renderer eligibility.
    let fresh = Sandbox::new();
    let no_link_prompt = drawable_order_prompt()
        .lines()
        .filter(|l| !l.contains(".prompt.svg"))
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    fresh.write("prompts/fresh.prompt.md", &no_link_prompt);
    fresh.init("main");
    fresh.commit("fresh drawable prompt without card dir or link");

    let fresh_res = fresh.run(&["lint", "--no-fix", "--fail-on-warning", "--json"]);
    assert_eq!(fresh_res.code, 0, "{fresh_res:?}");
    let fresh_doc = fresh_res.json();
    assert_eq!(fresh_doc["warnings"], json!([]), "{fresh_doc:#}");
    assert_eq!(
        fresh_doc["infos"],
        json!(["Info: 1 prompt card is missing/stale. Run pdd lint --fix. CI checks this."]),
        "{fresh_doc:#}"
    );
    assert!(
        fresh_doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["path"] == "prompts/fresh.prompt.md"
                && f["code"] == "prompt-card-missing"
                && f["severity"] == "info"),
        "{fresh_doc:#}"
    );

    // 2. Duplicate references to the SAME missing card count as 1 distinct card in summary
    // while preserving both per-line findings in `--json`.
    let dup = Sandbox::new();
    let dup_prompt = format!(
        "{}\nSee again: ![Order](../.pdd/cards/order.prompt.svg)\n",
        drawable_order_prompt()
    );
    dup.write("prompts/order.prompt.md", &dup_prompt);
    dup.init("main");
    dup.commit("duplicate card links");

    let dup_res = dup.run(&["lint", "--no-fix", "--fail-on-warning", "--json"]);
    assert_eq!(dup_res.code, 0, "{dup_res:?}");
    let dup_doc = dup_res.json();
    assert_eq!(
        dup_doc["infos"],
        json!(["Info: 1 prompt card is missing/stale. Run pdd lint --fix. CI checks this."]),
        "{dup_doc:#}"
    );
    let dup_missing: Vec<&Value> = dup_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "prompt-card-missing" && f["severity"] == "info")
        .collect();
    assert_eq!(dup_missing.len(), 2, "{dup_doc:#}");

    // 3. Single-writer guard: `PDD_SLICE_WORKER=1 pdd lint --fix` fixes prompt-local hygiene
    // (trailing newline) but NEVER creates or writes `.pdd/cards/*.svg`.
    let worker = Sandbox::new();
    let no_newline = no_link_prompt.trim_end_matches('\n');
    worker.write("prompts/worker.prompt.md", no_newline);
    worker.init("main");
    worker.commit("worker prompt without trailing newline or card");

    let worker_fix = worker.run_env(
        &["lint", "--fix", "--fail-on-warning", "--json"],
        &[("PDD_SLICE_WORKER", "1")],
    );
    assert_eq!(worker_fix.code, 0, "{worker_fix:?}");
    assert!(
        !worker.repo.join(".pdd/cards/worker.prompt.svg").exists(),
        "slice worker must never write .pdd/cards/"
    );
    assert!(
        fs::read_to_string(worker.repo.join("prompts/worker.prompt.md"))
            .unwrap()
            .ends_with('\n'),
        "prompt-local autofix should still run"
    );

    // Coordinator `pdd lint --fix` (without PDD_SLICE_WORKER) DOES create `.pdd/cards/worker.prompt.svg`.
    let coord_fix = worker.run(&["lint", "--fix", "--fail-on-warning", "--json"]);
    assert_eq!(coord_fix.code, 0, "{coord_fix:?}");
    assert!(
        worker.repo.join(".pdd/cards/worker.prompt.svg").is_file(),
        "coordinator lint --fix must sync .pdd/cards/"
    );
}

#[test]
fn real_git_sparse_checkout_suppresses_card_drift_and_blocks_fix_writes_and_prove_surfaces_infos() {
    // 1. Real `git sparse-checkout` excluding `.pdd/cards/`:
    //    - Both tracked-excluded cards AND brand-new untracked prompts suppress card drift on `pdd lint`.
    //    - `pdd lint --fix` does NOT write `.pdd/cards/` into the excluded directory.
    let s = Sandbox::new();
    s.write(
        "prompts/api/orders.prompt.md",
        &drawable_order_prompt().replace(
            "../.pdd/cards/order.prompt.svg",
            "../../.pdd/cards/api/orders.prompt.svg",
        ),
    );
    s.write(
        "prompts/web/home.prompt.md",
        &drawable_order_prompt().replace("Order", "Home").replace(
            "../.pdd/cards/order.prompt.svg",
            "../../.pdd/cards/web/home.prompt.svg",
        ),
    );
    s.init("main");
    assert_eq!(s.run(&["draw"]).code, 0);
    s.commit("initial prompts and cards");

    // Enable real cone sparse checkout including ONLY prompts/api (excluding .pdd/cards/).
    let sc_init = std::process::Command::new("git")
        .args(["sparse-checkout", "init", "--cone"])
        .current_dir(&s.repo)
        .output()
        .unwrap();
    assert!(sc_init.status.success(), "{sc_init:?}");
    let sc_set = std::process::Command::new("git")
        .args(["sparse-checkout", "set", "prompts/api"])
        .current_dir(&s.repo)
        .output()
        .unwrap();
    assert!(sc_set.status.success(), "{sc_set:?}");
    assert!(!s.repo.join(".pdd/cards").exists());

    // Add a brand-new untracked drawable prompt inside prompts/api with no card.
    let new_no_link = drawable_order_prompt()
        .lines()
        .filter(|l| !l.contains(".prompt.svg"))
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    s.write("prompts/api/new_endpoint.prompt.md", &new_no_link);

    let sparse_lint = s.run(&["lint", "--fail-on-warning", "--json"]);
    assert_eq!(sparse_lint.code, 0, "{sparse_lint:?}");
    let sdoc = sparse_lint.json();
    assert!(
        sdoc.get("infos").is_none(),
        "sparse checkout excluding .pdd/cards must suppress card Info: {sdoc:#}"
    );
    assert!(
        !sdoc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| matches!(
                f["code"].as_str(),
                Some("prompt-card-missing" | "prompt-card-stale" | "prompt-card-check-failed")
            )),
        "{sdoc:#}"
    );

    // Even if a leftover untracked `.pdd/cards/` directory exists on disk, cone exclusion still blocks writes!
    fs::create_dir_all(s.repo.join(".pdd/cards")).unwrap();
    let sparse_fix = s.run(&["lint", "--fix", "--fail-on-warning", "--json"]);
    assert_eq!(sparse_fix.code, 0, "{sparse_fix:?}");
    assert!(
        !s.repo.join(".pdd/cards/api/new_endpoint.prompt.svg").exists(),
        "real cone sparse checkout excluding .pdd/cards/ must never write cards even if leftover dir exists"
    );

    // Partial cone including `.pdd/cards/api` allows api cards while still excluding web cards!
    let sc_partial = std::process::Command::new("git")
        .args(["sparse-checkout", "set", "prompts/api", ".pdd/cards/api"])
        .current_dir(&s.repo)
        .output()
        .unwrap();
    assert!(sc_partial.status.success(), "{sc_partial:?}");
    let partial_lint = s.run(&["lint", "--fail-on-warning", "--json"]);
    assert_eq!(partial_lint.code, 0, "{partial_lint:?}");
    let pdoc_sc = partial_lint.json();
    assert_eq!(
        pdoc_sc["infos"],
        json!(["Info: 1 prompt card is missing/stale. Run pdd lint --fix. CI checks this."]),
        "partial cone .pdd/cards/api must still report api missing card: {pdoc_sc:#}"
    );

    // 2. `pdd prove` surfaces the collapsed 1-line Info summary in both JSON (`lint.infos`) and human output.
    let p = Sandbox::new();
    p.write("README.md", "# Demo\n");
    p.init("main");
    p.commit("base");
    p.write("prompts/order.prompt.md", drawable_order_prompt());
    let prove_json = p.run(&["prove", "--base", "main", "--include-untracked", "--json"]);
    let pdoc = prove_json.json();
    assert_eq!(
        pdoc["lint"]["infos"],
        json!(["Info: 1 prompt card is missing/stale. Run pdd lint --fix. CI checks this."]),
        "{pdoc:#}"
    );
    let prove_plain = p.run(&["prove", "--base", "main", "--include-untracked"]);
    assert!(
        prove_plain
            .stdout
            .contains("Info: 1 prompt card is missing/stale. Run pdd lint --fix. CI checks this."),
        "{prove_plain:?}"
    );
}

#[test]
fn local_lint_autofixes_cards_and_safe_hygiene_by_default_while_guarding_no_fix_ci_and_slice_workers(
) {
    // 1. Plain local `pdd lint` auto-creates missing card and auto-refreshes stale card by default,
    // prints concise Fixed: note, exits 0, and second run is completely clean with 0 writes.
    let s = Sandbox::new();
    s.write("prompts/order.prompt.md", drawable_order_prompt());
    s.init("main");
    s.commit("prompt with missing card");

    // 1a. `--no-fix` stays strictly read-only and prints the 1-line non-blocking Info summary.
    let ro = s.run(&["lint", "--no-fix", "--fail-on-warning"]);
    assert_eq!(ro.code, 0, "{ro:?}");
    assert!(
        !s.repo.join(".pdd/cards/order.prompt.svg").exists(),
        "--no-fix must never create missing cards on disk"
    );
    assert!(
        ro.stdout
            .contains("Info: 1 prompt card is missing/stale. Run pdd lint --fix. CI checks this."),
        "{ro:?}"
    );

    // 1b. `CI=true` and `GITHUB_ACTIONS=true` stay strictly read-only AND fail with blocking error (exit 1).
    for (env_k, env_v) in [("CI", "true"), ("GITHUB_ACTIONS", "true")] {
        let ci_res = s.run_env(&["lint", "--json"], &[(env_k, env_v)]);
        assert_eq!(ci_res.code, 1, "{env_k}={env_v}: {ci_res:?}");
        assert!(
            !s.repo.join(".pdd/cards/order.prompt.svg").exists(),
            "{env_k}={env_v} must never write files to disk"
        );
        let ci_doc = ci_res.json();
        assert_eq!(ci_doc["ok"], json!(false), "{ci_doc:#}");
        assert!(ci_doc.get("fixes_applied").is_none(), "{ci_doc:#}");
        assert!(
            ci_doc["findings"]
                .as_array()
                .unwrap()
                .iter()
                .any(|f| f["code"] == "prompt-card-missing" && f["severity"] == "error"),
            "{env_k}={env_v} must emit blocking error severity: {ci_doc:#}"
        );
    }

    // 1c. `PDD_SLICE_WORKER=1 pdd lint` stays strictly read-only and silent on `.pdd/cards/`.
    let sw_res = s.run_env(&["lint", "--json"], &[("PDD_SLICE_WORKER", "1")]);
    assert_eq!(sw_res.code, 0, "{sw_res:?}");
    assert!(
        !s.repo.join(".pdd/cards/order.prompt.svg").exists(),
        "PDD_SLICE_WORKER=1 must never write .pdd/cards/"
    );
    let sw_doc = sw_res.json();
    assert!(sw_doc.get("fixes_applied").is_none(), "{sw_doc:#}");
    assert!(sw_doc.get("infos").is_none(), "{sw_doc:#}");
    assert_eq!(sw_doc["findings"], json!([]), "{sw_doc:#}");

    // 1d. Plain local `pdd lint` (text mode) auto-creates the missing card and exits 0!
    let first = s.run(&["lint"]);
    assert_eq!(first.code, 0, "{first:?}");
    assert!(
        s.repo.join(".pdd/cards/order.prompt.svg").is_file(),
        "plain local pdd lint must auto-create missing card"
    );
    assert!(
        first
            .stdout
            .contains("Fixed: .pdd/cards/order.prompt.svg [prompt-card-sync]"),
        "{first:?}"
    );
    assert!(first.stdout.contains("Lint OK:"), "{first:?}");
    assert_eq!(s.run(&["draw", "--check"]).code, 0);

    // 1e. Second plain local `pdd lint` run is completely clean (zero Fixed: lines, exit 0).
    let second = s.run(&["lint"]);
    assert_eq!(second.code, 0, "{second:?}");
    assert!(!second.stdout.contains("Fixed:"), "{second:?}");
    assert!(second.stdout.contains("Lint OK:"), "{second:?}");

    // 1f. Make card stale: verify `--no-fix`, `CI=true`, and `PDD_SLICE_WORKER=1` leave stale content untouched,
    // then plain `pdd lint --json` auto-refreshes it with clean JSON stdout & `fixes_applied`!
    let stale_svg = "<svg>stale-card</svg>\n";
    s.write(".pdd/cards/order.prompt.svg", stale_svg);

    let ro_stale = s.run(&["lint", "--no-fix"]);
    assert_eq!(ro_stale.code, 0, "{ro_stale:?}");
    assert_eq!(
        fs::read_to_string(s.repo.join(".pdd/cards/order.prompt.svg")).unwrap(),
        stale_svg
    );
    assert!(
        ro_stale
            .stdout
            .contains("Info: 1 prompt card is missing/stale. Run pdd lint --fix. CI checks this."),
        "{ro_stale:?}"
    );

    let ci_stale = s.run_env(&["lint"], &[("CI", "true")]);
    assert_eq!(ci_stale.code, 1, "{ci_stale:?}");
    assert_eq!(
        fs::read_to_string(s.repo.join(".pdd/cards/order.prompt.svg")).unwrap(),
        stale_svg
    );

    let sw_stale = s.run_env(&["lint"], &[("PDD_SLICE_WORKER", "1")]);
    assert_eq!(sw_stale.code, 0, "{sw_stale:?}");
    assert_eq!(
        fs::read_to_string(s.repo.join(".pdd/cards/order.prompt.svg")).unwrap(),
        stale_svg
    );

    let json_refresh = s.run(&["lint", "--json"]);
    assert_eq!(json_refresh.code, 0, "{json_refresh:?}");
    assert!(
        !json_refresh.stdout.contains("Fixed:"),
        "--json stdout must never contain stray text lines: {}",
        json_refresh.stdout
    );
    let jr_doc = json_refresh.json();
    assert_eq!(jr_doc["ok"], json!(true), "{jr_doc:#}");
    assert!(
        jr_doc["fixes_applied"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "prompt-card-sync" && f["path"] == ".pdd/cards/order.prompt.svg"),
        "{jr_doc:#}"
    );
    assert_ne!(
        fs::read_to_string(s.repo.join(".pdd/cards/order.prompt.svg")).unwrap(),
        stale_svg
    );
    assert_eq!(s.run(&["draw", "--check"]).code, 0);
}

#[test]
fn local_default_lint_keeps_ui_design_link_behind_explicit_fix_and_fixes_newlines_and_link_case() {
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
    // CRLF prompt without trailing newline, with ./ prefix, unambiguous wrong-case link, and missing product/design.md.
    s.write(
        "prompts/home.prompt.md",
        concat!(
            "# Home\r\n\r\n",
            "Displays the main screen.\r\n\r\n",
            "## Appearance\r\n\r\n",
            "![Home](./views/home.ui.svg)\r\n\r\n",
            "<details>\r\n",
            "<summary>Inputs, outputs &amp; dependencies</summary>\r\n\r\n",
            "## Controls\r\n\r\n",
            "| Control | Takes | Returns |\r\n",
            "|---|---|---|\r\n",
            "| `Refresh` | `{}` | `{ ok: bool }` |\r\n\r\n",
            "## Dependencies\r\n\r\n",
            "- [Order](../contracts/Orders.md#order)\r\n\r\n",
            "</details>"
        ),
    );
    // LF prompt without trailing newline.
    s.write(
        "prompts/note.prompt.md",
        "# Note\n\nPlain note without newline",
    );
    s.init("main");
    s.commit("prompts with safe hygiene and missing ui design link");

    // Plain local `pdd lint --json` auto-fixes card, trailing-newline (preserving CRLF/LF), link-path-normalize,
    // and unambiguous link-case-fix — while leaving `ui-design-link` untouched!
    let default_run = s.run(&["lint", "--json"]);
    assert_eq!(default_run.code, 0, "{default_run:?}");
    let doc = default_run.json();
    let codes: Vec<&str> = doc["fixes_applied"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|v| v["code"].as_str())
        .collect();
    assert!(codes.contains(&"prompt-card-sync"), "{doc:#}");
    assert!(codes.contains(&"link-path-normalize"), "{doc:#}");
    assert!(codes.contains(&"link-case-fix"), "{doc:#}");
    assert!(codes.contains(&"trailing-newline"), "{doc:#}");
    assert!(
        !codes.contains(&"ui-design-link"),
        "default pdd lint must NOT apply ui-design-link without explicit --fix: {doc:#}"
    );
    assert!(
        has_finding(&doc, "ui-missing-design-link", "prompts/home.prompt.md"),
        "ui-missing-design-link warning must remain until explicit --fix: {doc:#}"
    );

    let home_after_default = fs::read_to_string(s.repo.join("prompts/home.prompt.md")).unwrap();
    assert!(
        !home_after_default.contains("product/design.md"),
        "{home_after_default}"
    );
    assert!(
        home_after_default.ends_with("\r\n"),
        "CRLF must be preserved: {home_after_default:?}"
    );
    assert!(
        home_after_default.contains("![Home](views/home.ui.svg)"),
        "{home_after_default}"
    );
    assert!(
        home_after_default.contains("- [Order](../contracts/orders.md#order)"),
        "{home_after_default}"
    );

    let note_after_default = fs::read_to_string(s.repo.join("prompts/note.prompt.md")).unwrap();
    assert!(
        note_after_default.ends_with('\n') && !note_after_default.ends_with("\r\n"),
        "LF must be preserved: {note_after_default:?}"
    );

    // Explicit `pdd lint --fix --json` DOES insert `ui-design-link` and clears all warnings!
    let explicit = s.run(&["lint", "--fix", "--fail-on-warning", "--json"]);
    assert_eq!(explicit.code, 0, "{explicit:?}");
    let edoc = explicit.json();
    assert!(
        edoc["fixes_applied"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v["code"] == "ui-design-link"),
        "{edoc:#}"
    );
    assert_eq!(edoc["warnings"], json!([]), "{edoc:#}");
    let home_after_fix = fs::read_to_string(s.repo.join("prompts/home.prompt.md")).unwrap();
    assert!(
        home_after_fix.contains("- [product/design.md](../product/design.md)"),
        "{home_after_fix}"
    );
}

#[test]
fn ci_diff_lint_in_planned_multi_slice_repo_still_fails_read_only_on_missing_card() {
    let s = Sandbox::new();
    s.write(
        "product/plan.md",
        "# App: plan\n\n## Runs\n\n| Run | Part | Slice | Stories | Needs | Owns |\n|---|---|---|---|---|---|\n| R1-api | api | Orders | S01 | — | prompts/api/** |\n",
    );
    s.init("main");
    s.commit("base plan");
    s.write(
        "prompts/api/orders.prompt.md",
        &drawable_order_prompt().replace(
            "../.pdd/cards/order.prompt.svg",
            "../../.pdd/cards/api/orders.prompt.svg",
        ),
    );

    // Locally (without CI): scoped diff in a planned repo is treated as a slice worker -> silent & read-only.
    let local_worker = s.run(&["lint", "--diff", "main", "--json"]);
    assert_eq!(local_worker.code, 0, "{local_worker:?}");
    assert!(!s.repo.join(".pdd/cards/api/orders.prompt.svg").exists());

    // In CI (`CI=true`): `--diff main` MUST NOT masquerade as a slice worker — it fails read-only on missing card!
    let ci_diff = s.run_env(&["lint", "--diff", "main", "--json"], &[("CI", "true")]);
    assert_eq!(ci_diff.code, 1, "{ci_diff:?}");
    assert!(!s.repo.join(".pdd/cards/api/orders.prompt.svg").exists());
    let doc = ci_diff.json();
    assert!(
        doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "prompt-card-missing" && f["severity"] == "error"),
        "{doc:#}"
    );
}
