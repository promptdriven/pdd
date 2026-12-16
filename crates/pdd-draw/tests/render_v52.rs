use pdd_draw::{
    collect_prompts, draw_paths, draw_paths_in, parse_world_str, render_prompt_file,
    render_prompt_str, svg_path_for, CardStatus, DrawOptions, Theme,
};
use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use tempfile::tempdir;

fn assert_valid_xml_svg(svg: &str) {
    let doc = roxmltree::Document::parse(svg).expect("rendered output must be valid XML");
    let root = doc.root_element();
    assert_eq!(root.tag_name().name(), "svg");
    assert!(root.attribute("viewBox").is_some());
}

fn vendored_pocket_prompts() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/pocket/prompts")
}

#[test]
fn vendored_pocket_prompts_match_v52_reference_byte_for_byte() {
    let pocket_root = vendored_pocket_prompts();
    assert!(
        pocket_root.is_dir(),
        "vendored Pocket fixtures must always exist in CI: {}",
        pocket_root.display()
    );
    let collected = collect_prompts(std::slice::from_ref(&pocket_root)).unwrap();
    assert_eq!(
        collected.prompts.len(),
        8,
        "expected 8 vendored pocket prompts"
    );

    for prompt_path in &collected.prompts {
        let first = render_prompt_file(prompt_path, Theme::Auto)
            .unwrap()
            .expect("every pocket prompt must render a card");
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
        let expected = fs::read_to_string(&ref_svg_path).unwrap_or_else(|e| {
            panic!(
                "missing vendored golden SVG {}: {e}",
                ref_svg_path.display()
            )
        });
        assert_eq!(
            first.svg,
            expected,
            "byte-for-byte mismatch vs V5.2 reference for {}",
            prompt_path.display()
        );
    }

    // Verify draw_paths --check passes cleanly on all 8 vendored Pocket prompts with 0 orphans.
    let report = draw_paths(
        std::slice::from_ref(&pocket_root),
        &DrawOptions {
            check: true,
            theme: Theme::Auto,
            out_dir: Some(pocket_root.clone()),
        },
    )
    .unwrap();
    assert!(report.ok, "check report failed: {report:?}");
    assert_eq!(report.fresh, 8);
    assert_eq!(report.stale, 0);
    assert_eq!(report.missing, 0);
    assert_eq!(report.orphan, 0);
    assert_eq!(report.failed, 0);
}

#[test]
fn parses_only_authoritative_details_block_and_ignores_prose_example_tables() {
    // An example table with `Takes | Returns` appears BEFORE `<details>` AND AFTER `</details>`,
    // plus an unrelated `<details>` block. Only the authoritative
    // `<details><summary>Inputs, outputs &amp; dependencies</summary>` table may be rendered.
    let md = r#"# Billing calculator

Example inputs and outputs:

| Example | Takes | Returns |
|---|---|---|
| `wrong_before` | `fake_in` | `fake_out` |

<details>
<summary>Examples</summary>

| Example | Takes | Returns |
|---|---|---|
| `wrong_other_details` | `bad_in` | `bad_out` |

</details>

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Operations

| Operation | Takes | Returns |
|---|---|---|
| `compute_total` | `line_items` | `invoice_total` |

</details>

## More examples

| Operation | Takes | Returns |
|---|---|---|
| `wrong_after` | `after_in` | `after_out` |
"#;
    let out = render_prompt_str(
        Path::new("prompts/billing/calc.prompt.md"),
        md,
        &HashMap::new(),
        Theme::Auto,
    )
    .unwrap()
    .expect("authoritative details table must render");
    assert!(out.problems.is_empty(), "problems: {:?}", out.problems);
    assert_eq!(out.entries, 1);
    assert!(out.svg.contains("compute_total"));
    assert!(out.svg.contains("line_items"));
    assert!(out.svg.contains("invoice_total"));
    for forbidden in [
        "wrong_before",
        "fake_in",
        "wrong_other_details",
        "wrong_after",
    ] {
        assert!(
            !out.svg.contains(forbidden),
            "must never render prose table entry {forbidden:?}"
        );
    }

    // A prompt with ONLY a prose `Takes | Returns` table outside `<details>` must cleanly skip.
    let prose_only = r#"# Helper

| Example | Takes | Returns |
|---|---|---|
| `example_only` | `a` | `b` |
"#;
    let skipped = render_prompt_str(
        Path::new("prompts/util/helper.prompt.md"),
        prose_only,
        &HashMap::new(),
        Theme::Auto,
    )
    .unwrap();
    assert!(
        skipped.is_none(),
        "prose-only table outside details must skip"
    );

    // Unclosed authoritative `<details>` fails loudly instead of swallowing the document.
    let unclosed = "# Broken\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Operations\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `go` | `x` | `y` |\n";
    let err = render_prompt_str(
        Path::new("prompts/util/broken.prompt.md"),
        unclosed,
        &HashMap::new(),
        Theme::Auto,
    )
    .unwrap_err();
    assert!(err.message.contains("unclosed"), "{err}");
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

    let opted_out = "---\nprompt_svg: false\n---\n\n# Helper\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Operations\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `go` | `x` | `y` |\n\n</details>\n";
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
    assert_eq!(out.inputs, 3);
    assert_eq!(out.outputs, 2);
    assert_eq!(out.merged, 1);
    assert_valid_xml_svg(&out.svg);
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
        assert_eq!(out.deps[0], 0);
        assert_eq!(out.deps[1], 0);
        assert_eq!(out.deps[2], 3);
        assert_eq!(out.deps[3], 2);
        assert!(out.svg.contains("not in world.md"));
        assert!(out.svg.contains("EXTERNAL PORTS"));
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
    assert!(!out.svg.contains("PORT BINDINGS"));
    assert_eq!(out.deps[3], 0);
    assert_valid_xml_svg(&out.svg);
}

#[test]
fn two_line_bar_wrap_and_88_port_full_width_deps_fallback() {
    let world =
        parse_world_str("| Key | Writer |\n|---|---|\n| `records` | `very-long-service-name` |\n");
    let mut ports = String::new();
    for i in 0..88 {
        ports.push_str(&format!("- `port_{i:02}.call`\n"));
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
    assert!(
        out.height <= 1200,
        "full-width fallback should keep 88 ports compact, got {}px",
        out.height
    );
    assert_valid_xml_svg(&out.svg);
}

#[test]
fn out_dir_preserves_relative_paths_for_same_stem_prompts_and_rejects_collisions() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let p1 = root.join("prompts/phone/pairing.prompt.md");
    let p2 = root.join("prompts/relay/pairing.prompt.md");
    fs::create_dir_all(p1.parent().unwrap()).unwrap();
    fs::create_dir_all(p2.parent().unwrap()).unwrap();
    let body = |op: &str| {
        format!(
            "# Pairing\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Operations\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `{op}` | `code` | `ok` |\n\n</details>\n"
        )
    };
    fs::write(&p1, body("phone_pair")).unwrap();
    fs::write(&p2, body("relay_pair")).unwrap();

    let out_dir = root.join("cards-out");
    let report = draw_paths_in(
        root,
        &[PathBuf::from("prompts")],
        &DrawOptions {
            check: false,
            theme: Theme::Auto,
            out_dir: Some(out_dir.clone()),
        },
    )
    .unwrap();
    assert!(report.ok);
    assert_eq!(report.written, 2);
    let svg1 = fs::read_to_string(out_dir.join("phone/pairing.prompt.svg")).unwrap();
    let svg2 = fs::read_to_string(out_dir.join("relay/pairing.prompt.svg")).unwrap();
    assert!(svg1.contains("phone_pair"));
    assert!(svg2.contains("relay_pair"));

    // Two external files outside cwd sharing the same `<part>/<stem>` collide and fail closed BEFORE writing.
    let ext_a = tempdir().unwrap();
    let ext_b = tempdir().unwrap();
    let fa = ext_a.path().join("shared/pairing.prompt.md");
    let fb = ext_b.path().join("shared/pairing.prompt.md");
    fs::create_dir_all(fa.parent().unwrap()).unwrap();
    fs::create_dir_all(fb.parent().unwrap()).unwrap();
    fs::write(&fa, body("op_a")).unwrap();
    fs::write(&fb, body("op_b")).unwrap();

    let collision_out = root.join("collision-out");
    let err = draw_paths_in(
        root,
        &[fa, fb],
        &DrawOptions {
            check: false,
            theme: Theme::Auto,
            out_dir: Some(collision_out.clone()),
        },
    )
    .unwrap_err();
    assert!(err.message.contains("collision"), "{err}");
    assert!(
        !collision_out.exists(),
        "collision must fail closed before writing any files"
    );
}

#[test]
fn draw_paths_detects_missing_stale_and_orphan_cards() {
    let tmp = tempdir().unwrap();
    let dir = tmp.path().join("prompts/demo");
    fs::create_dir_all(&dir).unwrap();
    let prompt = dir.join("calc.prompt.md");
    let card = tmp.path().join(".pdd/cards/demo/calc.prompt.svg");
    fs::write(
        &prompt,
        "# Calc\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Operations\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `add` | `{ a, b }` | `sum` |\n\n</details>\n",
    )
    .unwrap();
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
    assert!(card.is_file());
    assert!(!dir.join("calc.prompt.svg").exists());
    assert!(!card.with_file_name("notes.prompt.svg").exists());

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
    fs::write(&card, "<svg/>").unwrap();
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

    // Remove the I/O table and leave the mapped SVG to check orphan reporting.
    fs::write(&prompt, "# Calc\n\nTable removed.\n").unwrap();
    let r_orphan_removed_table = draw_paths(
        &[tmp.path().to_path_buf()],
        &DrawOptions {
            check: true,
            ..Default::default()
        },
    )
    .unwrap();
    assert!(!r_orphan_removed_table.ok);
    assert_eq!(r_orphan_removed_table.orphan, 1);
    assert_eq!(r_orphan_removed_table.cards[0].status, CardStatus::Orphan);

    // Also detect dangling .prompt.svg with no .prompt.md at all.
    fs::remove_file(&prompt).unwrap();
    let r_orphan_dangling = draw_paths(
        &[tmp.path().to_path_buf()],
        &DrawOptions {
            check: true,
            ..Default::default()
        },
    )
    .unwrap();
    assert!(!r_orphan_dangling.ok);
    assert_eq!(r_orphan_dangling.orphan, 1);
    assert_eq!(r_orphan_dangling.cards[0].status, CardStatus::Orphan);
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
fn ten_domain_archetypes_and_unicode_stress_render_zero_problems_zero_crossings() {
    let domains: &[(&str, &str)] = &[
        (
            "prompts/math/stats.prompt.md",
            "## Functions\n\n| Function | Takes | Returns |\n|---|---|---|\n| `mean` | `numbers[]` | `float` |\n| `median` | `numbers[]` | `float` |",
        ),
        (
            "prompts/ai/agent.prompt.md",
            "## Tools\n\n| Tool | Takes | Returns |\n|---|---|---|\n| `search_docs` | `{ query, limit }` | `results[]` |\n| `summarize` | `doc_text` | `summary` |",
        ),
        (
            "prompts/webhooks/stripe.prompt.md",
            "## Events\n\n| Event | Takes | Returns |\n|---|---|---|\n| `invoice.paid` | `webhook_payload` | `ack` |\n| `charge.failed` | `webhook_payload` | `alert` |",
        ),
        (
            "prompts/auth/oauth.prompt.md",
            "## Routes\n\n| Route | Takes | Returns |\n|---|---|---|\n| `POST /oauth/token` | `{ grant_type, code, verifier }` | `{ access_token, refresh_token }` |\n| `POST /oauth/revoke` | `{ token }` | `204` |",
        ),
        (
            "prompts/messaging/queue.prompt.md",
            "## Jobs\n\n| Job | Takes | Returns |\n|---|---|---|\n| `deliver_email` | `message_id` | `delivered` |\n| `retry_dead_letter` | `batch_id` | `requeued_count` |",
        ),
        (
            "prompts/i18n/unicode.prompt.md",
            "## Operations\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `format_label` | `日本語テキスト — greeting` | `formatted_label` |",
        ),
    ];
    for (path, section) in domains {
        let md = format!(
            "# Demo\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n{section}\n\n</details>\n"
        );
        let out = render_prompt_str(Path::new(path), &md, &HashMap::new(), Theme::Auto)
            .unwrap()
            .unwrap_or_else(|| panic!("{path} must render"));
        assert!(
            out.problems.is_empty(),
            "{path}: problems: {:?}",
            out.problems
        );
        assert_eq!(out.crossings, 0, "{path}: crossings");
        assert_valid_xml_svg(&out.svg);
    }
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
            "# Demo\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Operations\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `go` | `x` | `y` |\n\n</details>\n",
        )
        .unwrap();
    }
    let collected = collect_prompts(&[tmp.path().to_path_buf()]).unwrap();
    assert_eq!(collected.prompts.len(), 1);
    assert_eq!(collected.prompts[0], good);
}

#[cfg(unix)]
#[test]
fn draw_refuses_symlinked_prompt_svg_and_leaves_external_target_untouched() {
    use std::os::unix::fs::symlink;

    let repo = tempdir().unwrap();
    let outside = tempdir().unwrap();
    let prompts_dir = repo.path().join("prompts");
    fs::create_dir_all(&prompts_dir).unwrap();

    let prompt_md = "# Demo\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Operations\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `go` | `x` | `y` |\n\n</details>\n";
    fs::write(prompts_dir.join("foo.prompt.md"), prompt_md).unwrap();

    let external_target = outside.path().join("protected.txt");
    let sentinel = "DO NOT OVERWRITE EXTERNAL FILE\n";
    fs::write(&external_target, sentinel).unwrap();

    let symlink_svg = prompts_dir.join("foo.prompt.svg");
    symlink(&external_target, &symlink_svg).unwrap();

    // Write mode refuses the symlink and leaves the external target untouched.
    let report = draw_paths_in(
        repo.path(),
        &[PathBuf::from("prompts")],
        &DrawOptions::default(),
    )
    .unwrap();
    assert!(!report.ok, "symlinked SVG write must fail: {report:?}");
    assert_eq!(report.written, 0);
    assert_eq!(report.unchanged, 0);
    assert_eq!(report.failed, 1);
    assert_eq!(report.cards.len(), 1);
    assert_eq!(report.cards[0].status, CardStatus::Failed);
    assert!(
        report.cards[0]
            .problems
            .iter()
            .any(|p| p.to_ascii_lowercase().contains("symlink")),
        "expected symlink refusal error, got {:?}",
        report.cards[0].problems
    );
    assert_eq!(
        fs::read_to_string(&external_target).unwrap(),
        sentinel,
        "external symlink target must remain untouched"
    );
    assert!(
        fs::symlink_metadata(&symlink_svg)
            .unwrap()
            .file_type()
            .is_symlink(),
        "symlink entry itself must not be replaced"
    );

    // Check mode also refuses symlinked SVG outputs.
    let check_report = draw_paths_in(
        repo.path(),
        &[PathBuf::from("prompts")],
        &DrawOptions {
            check: true,
            ..Default::default()
        },
    )
    .unwrap();
    assert!(!check_report.ok);
    assert_eq!(check_report.failed, 1);
    assert_eq!(check_report.cards[0].status, CardStatus::Failed);
    assert!(check_report.cards[0]
        .problems
        .iter()
        .any(|p| p.to_ascii_lowercase().contains("symlink")));

    // Dangling symlink pointing outside the repo must not create the external target.
    fs::remove_file(&symlink_svg).unwrap();
    let external_missing = outside.path().join("must-not-be-created.svg");
    symlink(&external_missing, &symlink_svg).unwrap();
    let dangling_report = draw_paths_in(
        repo.path(),
        &[PathBuf::from("prompts")],
        &DrawOptions::default(),
    )
    .unwrap();
    assert!(!dangling_report.ok);
    assert_eq!(dangling_report.failed, 1);
    assert_eq!(dangling_report.written, 0);
    assert_eq!(dangling_report.cards[0].status, CardStatus::Failed);
    assert!(dangling_report.cards[0]
        .problems
        .iter()
        .any(|p| p.to_ascii_lowercase().contains("symlink")));
    assert!(
        !external_missing.exists(),
        "dangling symlink target must never be created"
    );

    // Symlinked parent directory inside --out-dir is also refused without touching outside dir.
    fs::remove_file(&symlink_svg).unwrap();
    let out_dir = repo.path().join("cards-out");
    fs::create_dir_all(&out_dir).unwrap();
    let sub_prompt_dir = prompts_dir.join("sub");
    fs::create_dir_all(&sub_prompt_dir).unwrap();
    fs::write(sub_prompt_dir.join("bar.prompt.md"), prompt_md).unwrap();
    symlink(outside.path(), out_dir.join("sub")).unwrap();

    let out_dir_report = draw_paths_in(
        repo.path(),
        &[PathBuf::from("prompts/sub/bar.prompt.md")],
        &DrawOptions {
            check: false,
            theme: Theme::Auto,
            out_dir: Some(out_dir.clone()),
        },
    )
    .unwrap();
    // Prompt is under `prompts/sub`, so out_dir path is `cards-out/prompts/sub/bar.prompt.svg`;
    // also test passing `prompts` directory so rel_base is `prompts` and out_svg hits `cards-out/sub/bar.prompt.svg`.
    assert!(out_dir_report.ok);
    let out_dir_walk = draw_paths_in(
        repo.path(),
        &[PathBuf::from("prompts")],
        &DrawOptions {
            check: false,
            theme: Theme::Auto,
            out_dir: Some(out_dir),
        },
    )
    .unwrap();
    assert!(!out_dir_walk.ok);
    assert!(out_dir_walk.cards.iter().any(|c| {
        c.status == CardStatus::Failed
            && c.problems
                .iter()
                .any(|p| p.to_ascii_lowercase().contains("symlink"))
    }));
    assert!(
        !outside.path().join("bar.prompt.svg").exists(),
        "symlinked parent directory under --out-dir must never be written through"
    );

    // Symlinked ancestor directory inside the repo output root itself refuses write and leaves external dir untouched.
    let outside_nested = outside.path().join("nested");
    fs::create_dir_all(&outside_nested).unwrap();
    fs::write(outside_nested.join("baz.prompt.md"), prompt_md).unwrap();
    let linked_ancestor = prompts_dir.join("linked_ancestor");
    symlink(outside.path(), &linked_ancestor).unwrap();
    let ancestor_report = draw_paths_in(
        repo.path(),
        &[PathBuf::from(
            "prompts/linked_ancestor/nested/baz.prompt.md",
        )],
        &DrawOptions::default(),
    )
    .unwrap();
    assert!(!ancestor_report.ok);
    assert_eq!(ancestor_report.written, 0);
    assert_eq!(ancestor_report.failed, 1);
    assert_eq!(ancestor_report.cards[0].status, CardStatus::Failed);
    assert!(ancestor_report.cards[0]
        .problems
        .iter()
        .any(|p| p.to_ascii_lowercase().contains("symlink")));
    assert!(
        !outside_nested.join("baz.prompt.svg").exists(),
        "symlinked ancestor directory inside repo root must never be written through"
    );
    fs::remove_file(&linked_ancestor).unwrap();

    // Valid stale regular `.prompt.svg` card updates cleanly and atomically with default file permissions.
    let regular_svg = prompts_dir.join("foo.prompt.svg");
    fs::write(&regular_svg, "<svg>stale</svg>\n").unwrap();
    let baseline_file = prompts_dir.join(".perm-baseline");
    fs::write(&baseline_file, "x").unwrap();
    let expected_mode = {
        use std::os::unix::fs::PermissionsExt;
        fs::metadata(&baseline_file).unwrap().permissions().mode() & 0o777
    };
    fs::remove_file(&baseline_file).unwrap();

    let update_report = draw_paths_in(
        repo.path(),
        &[PathBuf::from("prompts/foo.prompt.md")],
        &DrawOptions::default(),
    )
    .unwrap();
    assert!(
        update_report.ok,
        "stale regular card update failed: {update_report:?}"
    );
    assert_eq!(update_report.written, 1);
    assert_eq!(update_report.failed, 0);
    assert_eq!(update_report.cards[0].status, CardStatus::Written);
    assert!(!regular_svg.exists());
    let migrated_svg = repo.path().join(".pdd/cards/foo.prompt.svg");
    let updated_svg = fs::read_to_string(&migrated_svg).unwrap();
    assert_valid_xml_svg(&updated_svg);
    assert!(updated_svg.contains("go"));
    let actual_mode = {
        use std::os::unix::fs::PermissionsExt;
        fs::metadata(&migrated_svg).unwrap().permissions().mode() & 0o777
    };
    assert_eq!(
        actual_mode, expected_mode,
        "atomically updated SVG must keep standard default umask permissions (not 0600)"
    );
    // No leftover temp files in prompts_dir.
    let leftover_tmps: Vec<_> = fs::read_dir(&prompts_dir)
        .unwrap()
        .flatten()
        .filter(|e| e.file_name().to_string_lossy().ends_with(".tmp"))
        .collect();
    assert!(
        leftover_tmps.is_empty(),
        "leftover tmp files: {leftover_tmps:?}"
    );
}

#[test]
fn cross_folder_prompt_links_resolve_the_destination_folder() {
    use pdd_draw::model::prompt_id;

    assert_eq!(
        prompt_id(
            Path::new("work/prompts/cli/bar.prompt.md"),
            "../other/foo.prompt.md#operation",
        )
        .as_deref(),
        Some("other/foo")
    );

    #[cfg(windows)]
    assert_eq!(
        prompt_id(
            Path::new(r"\\?\C:\work\prompts\cli\bar.prompt.md"),
            "../other/foo.prompt.md",
        )
        .as_deref(),
        Some("other/foo")
    );
}
