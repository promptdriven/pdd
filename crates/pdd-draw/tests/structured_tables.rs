use pdd_draw::{
    compact_type_pill, draw_paths, load_prompt_str, render_prompt_str, CellKind, DrawOptions,
    LoadOutcome, Theme,
};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;
use tempfile::tempdir;

fn assert_github_safe_svg(svg: &str) {
    let doc = roxmltree::Document::parse(svg).expect("rendered SVG must be valid XML");
    let root = doc.root_element();
    assert_eq!(root.tag_name().name(), "svg");
    assert!(root.attribute("viewBox").is_some());
    for node in doc.descendants().filter(|n| n.is_element()) {
        let tag = node.tag_name().name();
        assert!(
            !matches!(tag, "clipPath" | "script" | "foreignObject"),
            "forbidden SVG tag <{tag}>"
        );
        for attr in node.attributes() {
            assert!(
                !matches!(attr.name(), "href" | "onload" | "onclick"),
                "forbidden SVG attribute {}",
                attr.name()
            );
        }
    }
}

/// Full visible text of every `<text>` element, with its `<tspan>` runs joined.
fn svg_texts(svg: &str) -> Vec<String> {
    let doc = roxmltree::Document::parse(svg).expect("rendered SVG must be valid XML");
    doc.descendants()
        .filter(|n| n.is_element() && n.tag_name().name() == "text")
        .map(|n| {
            n.descendants()
                .filter(|d| d.is_text())
                .filter_map(|d| d.text())
                .collect::<String>()
        })
        .collect()
}

fn has_text(texts: &[String], want: &str) -> bool {
    texts.iter().any(|t| t == want)
}

fn no_question_marks(texts: &[String]) -> bool {
    texts.iter().all(|t| !t.contains('?'))
}

/// CSS fill class of the field name inside the `<text>` element that reads `full_text`.
fn name_fill_class(svg: &str, full_text: &str, name: &str) -> Option<String> {
    let doc = roxmltree::Document::parse(svg).expect("rendered SVG must be valid XML");
    let text = doc.descendants().find(|n| {
        n.is_element()
            && n.tag_name().name() == "text"
            && n.descendants()
                .filter(|d| d.is_text())
                .filter_map(|d| d.text())
                .collect::<String>()
                == full_text
    })?;
    if let Some(run) = text
        .children()
        .find(|c| c.is_element() && c.text() == Some(name))
    {
        return run.attribute("class").map(str::to_string);
    }
    text.ancestors()
        .find_map(|a| a.attribute("class"))
        .map(str::to_string)
}

#[test]
fn ac1_grouped_required_optional_table_with_source_pill_and_compact_types() {
    let md = r#"# Room state transitions

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns |
|---|---|---|
| `advance_room` | `{ room_id: string, board_seq?: integer or null, day_consent_requests?: array<open object> or null } (from room_state_record)` | `{ accepted: boolean, next_seq: integer, closed_at: string or null, note?: text \| null }` |

</details>
"#;
    for theme in [Theme::Auto, Theme::Light, Theme::Dark] {
        let first = render_prompt_str(
            Path::new("prompts/game/room.prompt.md"),
            md,
            &HashMap::new(),
            theme,
        )
        .unwrap()
        .expect("must render");
        let second = render_prompt_str(
            Path::new("prompts/game/room.prompt.md"),
            md,
            &HashMap::new(),
            theme,
        )
        .unwrap()
        .expect("must render");

        assert_eq!(first.svg, second.svg, "must be deterministic for {theme:?}");
        assert!(
            first.problems.is_empty(),
            "{theme:?} problems: {:?}",
            first.problems
        );
        assert_eq!(first.crossings, 0);
        assert_github_safe_svg(&first.svg);

        // Header source pill & count badge
        assert!(first.svg.contains("from room_state_record"));
        assert!(first.svg.contains("1 req · 2 opt"));
        assert!(first.svg.contains("3 req · 1 opt"));
        assert!(first.svg.contains("OPTIONAL (2)"));
        assert!(first.svg.contains("OPTIONAL (1)"));

        // Compact type pills
        assert!(first.svg.contains(">str<"));
        assert!(first.svg.contains(">object[]<"));
        assert!(first.svg.contains(">bool<"));
        assert!(first.svg.contains(">int<"));
        assert!(first.svg.contains(">str or null<"));

        // Field names present and required grouped above OPTIONAL divider
        assert!(first.svg.contains("room_id"));
        assert!(first.svg.contains("board_seq"));
        assert!(first.svg.contains("day_consent_requests"));
        assert!(!first.svg.contains("more"));

        // No `?` anywhere in the tables: rows under the band drop it from the name and the
        // pill, and a required nullable field reads `or null` in words.
        let texts = svg_texts(&first.svg);
        for name in [
            "room_id",
            "board_seq",
            "day_consent_requests",
            "closed_at",
            "note",
        ] {
            assert!(has_text(&texts, name), "{theme:?}: missing row {name:?}");
        }
        for pill in ["int", "object[]", "str", "str or null"] {
            assert!(has_text(&texts, pill), "{theme:?}: missing pill {pill:?}");
        }
        assert!(no_question_marks(&texts), "{theme:?}: texts {texts:?}");

        // Verify exact model structure
        let LoadOutcome::Loaded(model) = load_prompt_str(
            Path::new("prompts/game/room.prompt.md"),
            md,
            &HashMap::new(),
        )
        .unwrap() else {
            panic!("expected loaded model");
        };
        let CellKind::Table(in_tbl) = &model.entries[0].takes.kind else {
            panic!("expected structured input table");
        };
        assert_eq!(in_tbl.source.as_deref(), Some("from room_state_record"));
        assert_eq!(in_tbl.fields.len(), 3);
        assert_eq!(in_tbl.fields[0].name, "room_id");
        assert!(!in_tbl.fields[0].optional);
        assert_eq!(in_tbl.fields[0].type_pill.as_ref().unwrap().label, "str");
        assert_eq!(in_tbl.fields[1].name, "board_seq");
        assert!(in_tbl.fields[1].optional);
        assert_eq!(in_tbl.fields[1].type_pill.as_ref().unwrap().label, "int");
        assert_eq!(in_tbl.fields[2].name, "day_consent_requests");
        assert!(in_tbl.fields[2].optional);
        assert_eq!(
            in_tbl.fields[2].type_pill.as_ref().unwrap().label,
            "object[]"
        );
    }
}

#[test]
fn ac2_nested_object_and_array_rows_plus_depth_aware_literals_and_generics() {
    let md = r#"# Voting engine

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns |
|---|---|---|
| `tally_votes` | `{ remaining_active_humans: array<{ principal_id: string, joined_order: integer }>, summary: { agree: int, disagree: int, note?: text }, filter: "a, b: c", pairs: Map<string, int>, limit?: int, owner: { id: string } \| null, tag: text? }` | `{ entries: [{ prompt: text, meta: { level1: { deep_leaf: int } } }], nullable_box?: { code: string, hint?: text } \| null }` |

</details>
"#;
    let out = render_prompt_str(
        Path::new("prompts/game/voting.prompt.md"),
        md,
        &HashMap::new(),
        Theme::Auto,
    )
    .unwrap()
    .expect("must render");

    assert!(out.problems.is_empty(), "problems: {:?}", out.problems);
    assert_eq!(out.crossings, 0);
    assert_github_safe_svg(&out.svg);

    // Compact structural pills and indented child marker
    assert!(out.svg.contains("array&lt;object&gt;"));
    assert!(out.svg.contains(">object<"));
    assert!(out.svg.contains(">object or null<"));
    assert!(out.svg.contains("↳ "));

    // Nested children rendered
    assert!(out.svg.contains("principal_id"));
    assert!(out.svg.contains("joined_order"));
    assert!(out.svg.contains("agree"));
    assert!(out.svg.contains("disagree"));

    // Quoted literal & generic type kept intact
    assert!(out.svg.contains("&quot;a, b: c&quot;"));
    assert!(out.svg.contains("Map&lt;string, int&gt;"));
    assert!(out.svg.contains("OPTIONAL (1)"));

    // Optional `↳` sub-rows drop `?` and share the muted style of rows under the band.
    let texts = svg_texts(&out.svg);
    assert!(has_text(&texts, "↳ note"), "texts: {texts:?}");
    assert!(has_text(&texts, "↳ hint"), "texts: {texts:?}");
    assert!(has_text(&texts, "↳ agree"));
    assert!(has_text(&texts, "limit"));
    assert!(has_text(&texts, "nullable_box"));
    // Required nullable fields read `or null` in words, including the `text?` shorthand.
    assert!(has_text(&texts, "object or null"));
    assert!(has_text(&texts, "str or null"));
    assert!(no_question_marks(&texts), "texts: {texts:?}");

    let muted = pdd_draw::canvas::cls_name('f', "muted");
    let body = pdd_draw::canvas::cls_name('f', "body");
    assert_eq!(
        name_fill_class(&out.svg, "limit", "limit").as_deref(),
        Some(muted)
    );
    assert_eq!(
        name_fill_class(&out.svg, "↳ note", "note").as_deref(),
        Some(muted)
    );
    assert_eq!(
        name_fill_class(&out.svg, "↳ hint", "hint").as_deref(),
        Some(muted)
    );
    assert_eq!(
        name_fill_class(&out.svg, "↳ agree", "agree").as_deref(),
        Some(body)
    );

    // Verify 2-level nesting cap: level1 is depth 2, so `{ deep_leaf: int }` stays in its pill
    let LoadOutcome::Loaded(model) = load_prompt_str(
        Path::new("prompts/game/voting.prompt.md"),
        md,
        &HashMap::new(),
    )
    .unwrap() else {
        panic!("expected loaded model");
    };
    let CellKind::Table(ret_tbl) = &model.entries[0].returns.kind else {
        panic!("expected structured return table");
    };
    let entries_field = &ret_tbl.fields[0];
    assert_eq!(entries_field.name, "entries");
    assert_eq!(entries_field.children.len(), 2);
    let meta_field = &entries_field.children[1];
    assert_eq!(meta_field.name, "meta");
    assert_eq!(meta_field.children.len(), 1);
    let level1_field = &meta_field.children[0];
    assert_eq!(level1_field.name, "level1");
    assert!(
        level1_field.children.is_empty(),
        "depth 2 must stop recursing and keep raw type pill"
    );
    assert_eq!(
        level1_field.type_pill.as_ref().unwrap().label,
        "{ deep_leaf: int }"
    );
}

#[test]
fn ac3_operation_subtitles_and_inline_contract_deduplication() {
    let md = r#"# Proof runner

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Summary | Takes | Returns |
|---|---|---|---|
| `run_prove` | Checks diff and tests | `{ base_ref: string, timeout?: integer }` | `{ exit_code: int, receipt?: [ProveReceipt](../../contracts/prove.md#provereceipt) }` |
| `verify_only` | — | `{ target: string }` | `{ ok: boolean }` |

## Dependencies

- [ProveReceipt](../../contracts/prove.md#provereceipt)
- [ExtraContract](../../contracts/prove.md#extracontract)

</details>

## Details

### `verify_only`

Validates static rules. Extra second sentence is ignored.
"#;
    let out = render_prompt_str(
        Path::new("prompts/cli/proof-runner.prompt.md"),
        md,
        &HashMap::new(),
        Theme::Auto,
    )
    .unwrap()
    .expect("must render");

    assert!(out.problems.is_empty(), "problems: {:?}", out.problems);
    assert_eq!(out.crossings, 0);
    assert_github_safe_svg(&out.svg);

    // Table Summary subtitle and heading first-sentence subtitle both rendered
    assert!(out.svg.contains("Checks diff and tests"));
    assert!(out.svg.contains("Validates static rules"));
    assert!(!out.svg.contains("Extra second sentence"));

    // ProveReceipt appears in the return table pill and is NOT repeated in bottom CONTRACTS;
    // ExtraContract remains in bottom CONTRACTS (deps[1] == 1).
    assert!(out.svg.contains(">ProveReceipt<"));
    assert_eq!(out.deps[1], 1, "ProveReceipt must not repeat in CONTRACTS");
    assert!(out.svg.contains("ExtraContract"));
}

#[test]
fn ac4_fallbacks_stay_920px_and_wide_tables_expand_up_to_1120px() {
    let fallback_md = r#"# Fallback checks

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns |
|---|---|---|
| `placeholder_obj` | `{ ... }` | `plain prose result` |
| `empty_obj` | `{}` | `single_token` |
| `malformed` | `{ a: string` | `{ a: int } \| { b: text }` |
| `top_array` | `[{ a: int }]` | [Order](../../contracts/orders.md#order) |
| `maybe_obj` | `{ version: text }?` | `ready or not?` |

## Dependencies

- [Order](../../contracts/orders.md#order)

</details>
"#;
    let fb_out = render_prompt_str(
        Path::new("prompts/test/fallbacks.prompt.md"),
        fallback_md,
        &HashMap::new(),
        Theme::Auto,
    )
    .unwrap()
    .expect("fallback card must render");
    assert!(
        fb_out.problems.is_empty(),
        "problems: {:?}",
        fb_out.problems
    );
    assert_eq!(fb_out.width, 920, "plain cards must stay 920px wide");
    assert_eq!(fb_out.deps[1], 0, "pure contract pill deduplicated");
    assert_github_safe_svg(&fb_out.svg);

    let LoadOutcome::Loaded(fb_model) = load_prompt_str(
        Path::new("prompts/test/fallbacks.prompt.md"),
        fallback_md,
        &HashMap::new(),
    )
    .unwrap() else {
        panic!("expected loaded");
    };
    assert_eq!(fb_model.entries[0].takes.kind, CellKind::Text);
    assert_eq!(fb_model.entries[1].takes.kind, CellKind::Text);
    assert_eq!(fb_model.entries[2].takes.kind, CellKind::Text);
    assert_eq!(fb_model.entries[2].returns.kind, CellKind::Text);
    assert_eq!(fb_model.entries[3].takes.kind, CellKind::Text);
    assert_eq!(fb_model.entries[3].returns.kind, CellKind::Contract);

    // Plain text boxes keep the cell text as written, `?` included.
    assert_eq!(fb_model.entries[4].takes.kind, CellKind::Text);
    assert_eq!(fb_model.entries[4].returns.kind, CellKind::Text);
    let fb_texts = svg_texts(&fb_out.svg).join(" ");
    assert!(fb_texts.contains("}?"), "texts: {fb_texts}");
    assert!(fb_texts.contains("ready or not?"), "texts: {fb_texts}");

    // Wide structured card expands dynamically up to 1120px
    let wide_md = r#"# Wide structured card

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns |
|---|---|---|
| `reconcile_deployment_state` | `{ deployment_execution_id: string, environment_region_code: string, target_cluster_identifier: string, rollback_strategy_override?: "immediate" \| "gradual" \| "manual" } (from deployment_request_record)` | `{ reconciliation_status_code: "applied" \| "skipped" \| "failed", applied_revision_number: integer, diagnostic_warning_messages?: array<string> or null } \| null` |

</details>
"#;
    let wide_out = render_prompt_str(
        Path::new("prompts/deploy/reconcile.prompt.md"),
        wide_md,
        &HashMap::new(),
        Theme::Auto,
    )
    .unwrap()
    .expect("wide card must render");
    assert!(
        wide_out.problems.is_empty(),
        "wide problems: {:?}",
        wide_out.problems
    );
    assert_eq!(wide_out.crossings, 0);
    assert!(
        wide_out.width > 920 && wide_out.width <= 1120,
        "expected structured card width in (920, 1120], got {}",
        wide_out.width
    );
    assert!(wide_out.svg.contains("| null"));
    assert!(wide_out.svg.contains("from deployment_request_record"));
    assert_github_safe_svg(&wide_out.svg);
}

#[test]
fn ac4_untyped_and_mixed_object_cells_render_as_tables_with_empty_type_cells() {
    let md = r#"# Login pool

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns |
|---|---|---|
| `acquire_lease` | `{ lease, env }` | `{ ok, item?, error? }` |
| `draw_paths` | `{ cwd, paths: text[], out_dir? }` | `{ codex_home, auth_path, config_path }` |

</details>
"#;
    let path = Path::new("prompts/cli/login-pool.prompt.md");
    let LoadOutcome::Loaded(model) = load_prompt_str(path, md, &HashMap::new()).unwrap() else {
        panic!("expected loaded model");
    };

    let field_shape = |kind: &CellKind| -> Vec<(String, bool, Option<String>)> {
        let CellKind::Table(tbl) = kind else {
            panic!("expected a structured table, got {kind:?}");
        };
        tbl.fields
            .iter()
            .map(|f| {
                (
                    f.name.clone(),
                    f.optional,
                    f.type_pill.as_ref().map(|p| p.label.clone()),
                )
            })
            .collect()
    };
    let row = |name: &str, optional: bool, pill: Option<&str>| {
        (name.to_string(), optional, pill.map(str::to_string))
    };

    assert_eq!(
        field_shape(&model.entries[0].takes.kind),
        vec![row("lease", false, None), row("env", false, None)]
    );
    assert_eq!(
        field_shape(&model.entries[0].returns.kind),
        vec![
            row("ok", false, None),
            row("item", true, None),
            row("error", true, None)
        ]
    );
    assert_eq!(
        field_shape(&model.entries[1].takes.kind),
        vec![
            row("cwd", false, None),
            row("paths", false, Some("str[]")),
            row("out_dir", true, None)
        ]
    );
    assert_eq!(
        field_shape(&model.entries[1].returns.kind),
        vec![
            row("codex_home", false, None),
            row("auth_path", false, None),
            row("config_path", false, None)
        ]
    );

    for theme in [Theme::Auto, Theme::Light, Theme::Dark] {
        let out = render_prompt_str(path, md, &HashMap::new(), theme)
            .unwrap()
            .expect("must render");
        assert!(out.problems.is_empty(), "{theme:?}: {:?}", out.problems);
        assert_eq!(out.crossings, 0);
        assert!(out.width <= 1120, "width {}", out.width);
        assert_github_safe_svg(&out.svg);

        let texts = svg_texts(&out.svg);
        for want in [
            "2 req",
            "1 req · 2 opt",
            "2 req · 1 opt",
            "3 req",
            "OPTIONAL (2)",
            "OPTIONAL (1)",
            "str[]",
        ] {
            assert!(has_text(&texts, want), "{theme:?}: missing {want:?}");
        }
        for name in [
            "lease",
            "env",
            "ok",
            "item",
            "error",
            "cwd",
            "paths",
            "out_dir",
            "codex_home",
            "auth_path",
            "config_path",
        ] {
            assert!(has_text(&texts, name), "{theme:?}: missing row {name:?}");
            assert!(!has_text(&texts, &format!("{name}?")));
        }
        // Untyped rows draw no type pill, so no compact type label besides `paths` appears.
        for pill in ["str", "int", "bool", "object", "num"] {
            assert!(
                !has_text(&texts, pill),
                "{theme:?}: unexpected pill {pill:?}"
            );
        }
        assert!(
            !out.svg.contains("{ lease, env }"),
            "untyped object must not fall back to a text box"
        );
    }
}

#[test]
fn ac5_mixed_typed_untyped_trailing_unions_stress_and_check_roundtrip() {
    let md = r#"# Edge cases and check roundtrip

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns |
|---|---|---|
| `mixed_fields` | `{ cwd, paths: text[], out_dir?, }` | `{ "content-type": string, ok: bool } \| null` |
| `all_optional` | `{ cursor?: string, limit?: integer } (from very_long_pagination_query_record_name_v2)` | `{ items: { id: string, active: bool }[] }` |

</details>
"#;
    let tmp = tempdir().unwrap();
    let p = tmp.path().join("prompts/app/edge.prompt.md");
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(&p, md).unwrap();

    // Write mode
    let write_rep = draw_paths(&[tmp.path().to_path_buf()], &DrawOptions::default()).unwrap();
    assert!(write_rep.ok, "write failed: {write_rep:?}");
    assert_eq!(write_rep.written, 1);
    assert_eq!(write_rep.failed, 0);

    // Check mode verifies byte-for-byte freshness
    let check_rep = draw_paths(
        &[tmp.path().to_path_buf()],
        &DrawOptions {
            check: true,
            ..Default::default()
        },
    )
    .unwrap();
    assert!(check_rep.ok, "check failed: {check_rep:?}");
    assert_eq!(check_rep.fresh, 1);
    assert_eq!(check_rep.stale, 0);

    let svg = fs::read_to_string(tmp.path().join(".pdd/cards/app/edge.prompt.svg")).unwrap();
    assert_github_safe_svg(&svg);
    assert!(svg.contains("cwd"));
    assert!(svg.contains("str[]"));
    assert!(svg.contains("out_dir"));
    assert!(svg.contains("&quot;content-type&quot;"));
    assert!(svg.contains("| null"));
    assert!(svg.contains("2 opt"));
    assert!(svg.contains("OPTIONAL (2)"));
    assert!(svg.contains("1 req"));
}

#[test]
fn compact_type_pill_maps_primitives_nullables_contracts_and_custom_types() {
    let contracts: HashSet<String> = ["ProveReceipt".to_string(), "Order".to_string()]
        .into_iter()
        .collect();

    // (raw type, label on a required field, label on an optional field, tone)
    let cases = [
        ("string", "str", "str", "P"),
        ("text", "str", "str", "P"),
        ("string or null", "str or null", "str", "P"),
        ("text | null", "str or null", "str", "P"),
        ("text?", "str or null", "str", "P"),
        ("integer", "int", "int", "E"),
        ("int", "int", "int", "E"),
        ("integer or null", "int or null", "int", "E"),
        ("number", "num", "num", "E"),
        ("float", "float", "float", "E"),
        ("boolean", "bool", "bool", "C"),
        ("bool | null", "bool or null", "bool", "C"),
        ("object", "object", "object", "S"),
        ("open object", "object", "object", "S"),
        ("array<object>", "array<object>", "array<object>", "S"),
        (
            "array<open object> or null",
            "object[] or null",
            "object[]",
            "S",
        ),
        ("object[]", "object[]", "object[]", "S"),
        ("text[]", "str[]", "str[]", "P"),
        ("array<int>", "int[]", "int[]", "E"),
        ("ProveReceipt", "ProveReceipt", "ProveReceipt", "C"),
        (
            "ProveReceipt | null",
            "ProveReceipt or null",
            "ProveReceipt",
            "C",
        ),
        ("Order[] or null", "Order[] or null", "Order[]", "C"),
        ("Custom | null", "Custom or null", "Custom", "X"),
        (
            "\"auto\" | \"light\" | \"dark\"",
            "\"auto\" | \"light\" | \"dark\"",
            "\"auto\" | \"light\" | \"dark\"",
            "X",
        ),
        (
            "Map<string, int>",
            "Map<string, int>",
            "Map<string, int>",
            "X",
        ),
    ];

    for (raw, want_required, want_optional, want_tone) in cases {
        for (optional, want_label) in [(false, want_required), (true, want_optional)] {
            let got = compact_type_pill(raw, &contracts, optional);
            assert_eq!(
                (got.label.as_str(), got.tone.as_str()),
                (want_label, want_tone),
                "compact_type_pill({raw:?}, optional: {optional})"
            );
            assert!(!got.label.ends_with('?'), "{raw:?} must never end in `?`");
        }
    }
}
