use pdd_draw::{
    collect_prompts, draw_paths, parse_world_str, render_prompt_file, render_prompt_str,
    svg_path_for, CardStatus, DrawOptions, Theme,
};
use std::collections::HashMap;
use std::fs;
use std::path::Path;
use tempfile::tempdir;

fn assert_valid_xml_svg(svg: &str) {
    let doc = roxmltree::Document::parse(svg).expect("rendered output must be valid XML");
    let root = doc.root_element();
    assert_eq!(root.tag_name().name(), "svg");
    assert!(root.attribute("viewBox").is_some());
}

#[test]
fn pocket_rewrite_prompts_match_v52_reference_byte_for_byte() {
    let pocket_root = Path::new("/home/ubuntu/fleet-dec9/remake-spec/pocket-rewrite/prompts");
    if !pocket_root.is_dir() {
        // External local spec folder not present in CI; covered by embedded fixtures below.
        return;
    }
    let collected = collect_prompts(&[pocket_root.to_path_buf()]).unwrap();
    assert_eq!(
        collected.prompts.len(),
        8,
        "expected 8 pocket-rewrite prompts"
    );

    for prompt_path in &collected.prompts {
        let first = render_prompt_file(prompt_path, Theme::Auto)
            .unwrap()
            .expect("every pocket-rewrite prompt must render a card");
        let second = render_prompt_file(prompt_path, Theme::Auto)
            .unwrap()
            .expect("second render");
        assert_eq!(
            first.svg,
            second.svg,
            "non-deterministic output for {}",
            prompt_path.display()
        );
        assert!(
            first.problems.is_empty(),
            "{}: validation problems: {:?}",
            prompt_path.display(),
            first.problems
        );
        assert_eq!(
            first.crossings,
            0,
            "{}: arrow crossings",
            prompt_path.display()
        );
        assert_valid_xml_svg(&first.svg);

        let ref_svg_path = svg_path_for(prompt_path, None);
        if ref_svg_path.is_file() {
            let expected = fs::read_to_string(&ref_svg_path).unwrap();
            assert_eq!(
                first.svg,
                expected,
                "byte-for-byte mismatch vs V5.2 reference for {}",
                prompt_path.display()
            );
        }
    }

    // Verify draw_paths --check passes cleanly on pocket-rewrite/prompts without writing anything.
    let report = draw_paths(
        &[pocket_root.to_path_buf()],
        &DrawOptions {
            check: true,
            theme: Theme::Auto,
            out_dir: None,
        },
    )
    .unwrap();
    assert!(report.ok, "check report failed: {report:?}");
    assert_eq!(report.fresh, 8);
    assert_eq!(report.stale, 0);
    assert_eq!(report.missing, 0);
    assert_eq!(report.failed, 0);
}

#[test]
fn silent_skip_returns_none_for_helper_without_io_table_and_opt_out() {
    let helper = "# Tiny helper\n\nFormats dates for display.\n\n## Rules\n\nUse ISO-8601.\n";
    let res = render_prompt_str(
        Path::new("prompts/util/dates.prompt.md"),
        helper,
        &HashMap::new(),
        Theme::Auto,
    )
    .unwrap();
    assert!(res.is_none());

    let opted_out = "---\nprompt_svg: false\n---\n\n# Helper\n\n## Operations\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `go` | `x` | `y` |\n";
    let res2 = render_prompt_str(
        Path::new("prompts/util/helper.prompt.md"),
        opted_out,
        &HashMap::new(),
        Theme::Auto,
    )
    .unwrap();
    assert!(res2.is_none());
}

#[test]
fn adjacent_only_merge_guarantees_zero_crossings_and_omits_dash() {
    // Non-adjacent rows share `A` (`row 1` and `row 3` take `A`, `row 2` takes `B`).
    // Adjacent-only merge must keep them separate so arrows never cross.
    // Row 4 has `—` in Takes and Returns -> omitted (no node, no arrow).
    let md = r#"# Scheduler

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Triggers

| Trigger | Takes | Returns | Calls |
|---|---|---|---|
| `start` | [Job](../../contracts/jobs.md#job) | `ok` | — |
| `pause` | `job_id` | `ok` | — |
| `resume` | [Job](../../contracts/jobs.md#job) | `done` | — |
| `noop` | — | — | — |

## Dependencies

- [Job](../../contracts/jobs.md#job)

</details>
"#;
    let out = render_prompt_str(
        Path::new("prompts/worker/scheduler.prompt.md"),
        md,
        &HashMap::new(),
        Theme::Auto,
    )
    .unwrap()
    .expect("renders");
    assert!(out.problems.is_empty(), "problems: {:?}", out.problems);
    assert_eq!(out.crossings, 0);
    // 3 input groups: Job (row 0), job_id (row 1), Job (row 2). Row 3 is `—` (omitted).
    assert_eq!(out.inputs, 3);
    // 2 output groups: `ok` merged across adjacent rows 0..=1, `done` on row 2. Row 3 omitted.
    assert_eq!(out.outputs, 2);
    assert_eq!(out.merged, 1);
    assert_valid_xml_svg(&out.svg);
    // Contract drawn on input node -> not duplicated in CONTRACTS box below.
    assert_eq!(out.deps[1], 0);
}

#[test]
fn fused_shared_state_inline_subprompts_port_bindings_and_themes() {
    let world = parse_world_str(
        "| Key | Writer |\n|---|---|\n| `orders` | `billing` |\n| `audit` | `ledger` |\n",
    );
    let md = r#"# Order router

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Routes

| Route | Takes | Returns | Calls |
|---|---|---|---|
| `POST /orders` | [OrderReq](../../contracts/orders.md#orderreq) | [Order](../../contracts/orders.md#order) | `validator.check`, `ledger/audit.record` |
| `GET /orders/:id` | `id` | [Order](../../contracts/orders.md#order) | `db.read` |

## Shared state

- `orders` — `r/w` — [Order](../../contracts/orders.md#order)
- `audit` — `reads` — [AuditEntry](../../contracts/audit.md#auditentry)
- `ghost` — `r/w`

## External ports

- `db.read`
- `mailer.send`

## Dependencies

- [Validator](validator.prompt.md)
- [Audit](../ledger/audit.prompt.md)
- [OrderReq](../../contracts/orders.md#orderreq)
- [Order](../../contracts/orders.md#order)
- [AuditEntry](../../contracts/audit.md#auditentry)

</details>
"#;
    for theme in [Theme::Auto, Theme::Light, Theme::Dark] {
        let out = render_prompt_str(
            Path::new("prompts/billing/router.prompt.md"),
            md,
            &world,
            theme,
        )
        .unwrap()
        .expect("renders");
        assert!(out.problems.is_empty(), "{theme:?}: {:?}", out.problems);
        assert_eq!(out.crossings, 0);
        assert_eq!(out.inline, 2);
        // Both prompts are drawn inline -> 0 left in PROMPTS box
        assert_eq!(out.deps[0], 0);
        // All contracts drawn on nodes or fused in state -> 0 left in CONTRACTS box
        assert_eq!(out.deps[1], 0);
        // 3 state pills (`orders` r/w, `audit` reads, `ghost` not in world.md)
        assert_eq!(out.deps[2], 3);
        // 2 external ports
        assert_eq!(out.deps[3], 2);
        assert!(out.svg.contains("not in world.md"));
        assert!(out.svg.contains("EXTERNAL PORTS"));
        // Same-part prompt `billing/validator` renders as short `validator`; cross-part stays `ledger/audit`.
        assert!(out.svg.contains(">validator<"));
        assert!(out.svg.contains(">ledger/audit<"));
        match theme {
            Theme::Auto => assert!(out.svg.contains("@media (prefers-color-scheme:dark)")),
            Theme::Light | Theme::Dark => {
                assert!(!out.svg.contains("@media (prefers-color-scheme:dark)"))
            }
        }
        assert_valid_xml_svg(&out.svg);
    }
}

#[test]
fn storage_adapter_port_bindings_and_stores_tag() {
    let world = parse_world_str("| Key | Writer |\n|---|---|\n| `users` | `auth` |\n");
    let md = r#"---
kind: native-only
reason: owns SQLite file I/O
---

# SQLite store

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Port bindings

| Port | Takes | Returns |
|---|---|---|
| `world_store.get` | `key` | `value` |
| `world_store.put` | `{ key, value }` | `ok` |

## Shared state

- `users` — `stores` — [User](../../contracts/users.md#user)

## Dependencies

- [User](../../contracts/users.md#user)

</details>
"#;
    let out = render_prompt_str(
        Path::new("prompts/storage/sqlite.prompt.md"),
        md,
        &world,
        Theme::Auto,
    )
    .unwrap()
    .expect("renders");
    assert!(out.problems.is_empty(), "{:?}", out.problems);
    assert!(out.svg.contains("stores"));
    // Because the interface table IS under `## Port bindings`, no duplicate PORT BINDINGS box is drawn.
    assert!(!out.svg.contains("PORT BINDINGS"));
    assert_eq!(out.deps[3], 0);
    assert_valid_xml_svg(&out.svg);
}

#[test]
fn two_line_bar_wrap_and_full_width_deps_fallback() {
    let world =
        parse_world_str("| Key | Writer |\n|---|---|\n| `records` | `very-long-service-name` |\n");
    let mut ports = String::new();
    for i in 0..18 {
        ports.push_str(&format!("- `external_port_endpoint_{i:02}.invoke`\n"));
    }
    let md = format!(
        r#"# Very long module name

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Operations

| Operation | Takes | Returns |
|---|---|---|
| `execute_workflow_step` | `{{ tenant_id, payload, deadline }}` | `{{ ok, result }}` |

## Shared state

- `records` — `r/w` — [Record](../../contracts/records.md#record)

## External ports

{ports}

## Dependencies

- [Record](../../contracts/records.md#record)

</details>
"#
    );
    let out = render_prompt_str(
        Path::new("prompts/very-long-service-name/super-long-orchestrator-module.prompt.md"),
        &md,
        &world,
        Theme::Auto,
    )
    .unwrap()
    .expect("renders");
    assert!(out.problems.is_empty(), "{:?}", out.problems);
    assert!(out.stacked, "expected full-width dependencies fallback");
    assert_valid_xml_svg(&out.svg);
}

#[test]
fn draw_paths_writes_then_checks_fresh_stale_and_missing() {
    let tmp = tempdir().unwrap();
    let dir = tmp.path().join("prompts/demo");
    fs::create_dir_all(&dir).unwrap();
    let prompt = dir.join("calc.prompt.md");
    fs::write(
        &prompt,
        "# Calc\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Operations\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `add` | `{ a, b }` | `sum` |\n\n</details>\n",
    )
    .unwrap();
    // Helper without table -> skipped cleanly
    fs::write(dir.join("notes.prompt.md"), "# Notes\n\nJust prose.\n").unwrap();

    // Missing in --check mode -> ok = false, missing = 1
    let r_missing = draw_paths(
        &[tmp.path().to_path_buf()],
        &DrawOptions {
            check: true,
            ..Default::default()
        },
    )
    .unwrap();
    assert!(!r_missing.ok);
    assert_eq!(r_missing.missing, 1);
    assert_eq!(r_missing.skipped.len(), 1);
    assert_eq!(r_missing.cards[0].status, CardStatus::Missing);

    // Draw -> writes SVG
    let r_write = draw_paths(&[tmp.path().to_path_buf()], &DrawOptions::default()).unwrap();
    assert!(r_write.ok);
    assert_eq!(r_write.written, 1);
    assert!(dir.join("calc.prompt.svg").is_file());
    assert!(!dir.join("notes.prompt.svg").exists());

    // Second draw -> unchanged
    let r_unchanged = draw_paths(&[tmp.path().to_path_buf()], &DrawOptions::default()).unwrap();
    assert!(r_unchanged.ok);
    assert_eq!(r_unchanged.unchanged, 1);
    assert_eq!(r_unchanged.written, 0);

    // --check -> fresh
    let r_fresh = draw_paths(
        &[tmp.path().to_path_buf()],
        &DrawOptions {
            check: true,
            ..Default::default()
        },
    )
    .unwrap();
    assert!(r_fresh.ok);
    assert_eq!(r_fresh.fresh, 1);

    // Tamper SVG -> --check reports stale
    fs::write(dir.join("calc.prompt.svg"), "<svg/>").unwrap();
    let r_stale = draw_paths(
        &[tmp.path().to_path_buf()],
        &DrawOptions {
            check: true,
            ..Default::default()
        },
    )
    .unwrap();
    assert!(!r_stale.ok);
    assert_eq!(r_stale.stale, 1);
    assert_eq!(r_stale.cards[0].status, CardStatus::Stale);
}

#[test]
fn cli_commands_with_main_signature_and_multi_contract_cells() {
    let world = parse_world_str("| Key | Writer |\n|---|---|\n| `sessions` | `agent` |\n");
    let md = r#"# Host daemon

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

Entry: `main({ argv, stdin })`

## Commands

| Command | Takes | Returns | Calls |
|---|---|---|---|
| `pair` | [PairReq](../../contracts/pair.md#pairreq) + [HostInfo](../../contracts/host.md#hostinfo) | `0` or `1` | `bridge.start` |
| `status` | — | `status \| summary` | — |

## Shared state

- `sessions` — `r/w` — [Session](../../contracts/session.md#session) and [HostInfo](../../contracts/host.md#hostinfo)

## Port bindings

- `daemon.socket`

## Dependencies

- [Bridge](bridge.prompt.md)
- [PairReq](../../contracts/pair.md#pairreq)
- [HostInfo](../../contracts/host.md#hostinfo)
- [Session](../../contracts/session.md#session)

</details>
"#;
    let out = render_prompt_str(
        Path::new("prompts/agent/host-daemon.prompt.md"),
        md,
        &world,
        Theme::Auto,
    )
    .unwrap()
    .expect("renders");
    assert!(out.problems.is_empty(), "problems: {:?}", out.problems);
    assert!(out.svg.contains("main({ argv, stdin })"));
    assert!(out.svg.contains("PORT BINDINGS"));
    assert!(out.svg.contains("provides"));
    assert!(out.svg.contains("Session, HostInfo"));
    assert!(out.svg.contains("status | summary"));
    assert_valid_xml_svg(&out.svg);
}

#[test]
fn ui_controls_with_tag_ids_and_screen_state() {
    let md = r#"# Pairing screen

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Controls

| Control | Tag#id | Takes | Returns | Calls |
|---|---|---|---|---|
| Code | `input#code` | `type` | `state.code` | — |
| Confirm | `button#confirm`, `form#pair` | `click` | `state.status` | — |

## Screen state

| Field | First value |
|---|---|
| `state.code` | `""` |
| `state.status` | `null` |

</details>
"#;
    let out = render_prompt_str(
        Path::new("prompts/phone/pairing.prompt.md"),
        md,
        &HashMap::new(),
        Theme::Auto,
    )
    .unwrap()
    .expect("renders");
    assert!(out.problems.is_empty(), "problems: {:?}", out.problems);
    assert_eq!(out.entries, 2);
    assert_eq!(out.word, "controls");
    assert!(out.svg.contains("input#code"));
    assert!(out.svg.contains("button#confirm"));
    assert_valid_xml_svg(&out.svg);
}

#[test]
fn skips_hidden_fixture_and_build_folders_cleanly() {
    let tmp = tempdir().unwrap();
    let hidden = tmp.path().join(".hidden/a.prompt.md");
    let fixture = tmp.path().join("fixtures/b.prompt.md");
    let target = tmp.path().join("target/c.prompt.md");
    let good = tmp.path().join("prompts/app/d.prompt.md");
    for p in [&hidden, &fixture, &target, &good] {
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(
            p,
            "# Demo\n\n## Operations\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `go` | `x` | `y` |\n",
        )
        .unwrap();
    }
    let collected = collect_prompts(&[tmp.path().to_path_buf()]).unwrap();
    assert_eq!(collected.prompts.len(), 1);
    assert_eq!(collected.prompts[0], good);
}
