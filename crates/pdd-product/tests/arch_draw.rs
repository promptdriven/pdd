//! `pdd product draw`: goldens, determinism and people's text.
//! Set `PDD_UPDATE_DRAW_GOLDEN=1` to rewrite the goldens after an intended change.

use pdd_core::graph::draw::{draw_architecture, draw_entity_map, DrawInputs};
use pdd_core::graph::{
    ArchGraph, GraphBoundary, GraphLink, GraphNode, GraphPart, GraphWorldWriter, ARCH_GRAPH_SCHEMA,
};
use pdd_product::draw::run_product_draw;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const DRAWN_FILES: [&str; 3] = [
    "product/architecture.md",
    "contracts/orders.md",
    "contracts/tickets.md",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn copy_dir(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_dir(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).unwrap();
        }
    }
}

fn git(dir: &Path, args: &[&str]) {
    let status = Command::new("git")
        .args(args)
        .current_dir(dir)
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .status()
        .unwrap();
    assert!(status.success(), "git {args:?} failed");
}

/// A fresh Git repository holding the coffee graph fixture.
fn coffee_repo() -> tempfile::TempDir {
    let tmp = tempfile::tempdir().unwrap();
    copy_dir(
        &repo_root().join("test/fixtures/arch-graph/coffee"),
        tmp.path(),
    );
    git(tmp.path(), &["init", "-q"]);
    git(tmp.path(), &["add", "-A"]);
    tmp
}

fn read(root: &Path, rel: &str) -> String {
    fs::read_to_string(root.join(rel)).unwrap()
}

fn draw(root: &Path, check: bool) -> (i32, String) {
    run_product_draw(root, check)
}

#[test]
fn coffee_pictures_match_the_goldens() {
    let repo = coffee_repo();
    let (code, out) = draw(repo.path(), false);
    assert_eq!(code, 0, "{out}");
    let golden_dir = repo_root().join("test/fixtures/arch-draw/coffee");
    for rel in DRAWN_FILES {
        let actual = read(repo.path(), rel);
        let golden = golden_dir.join(rel);
        if std::env::var_os("PDD_UPDATE_DRAW_GOLDEN").is_some() {
            fs::create_dir_all(golden.parent().unwrap()).unwrap();
            fs::write(&golden, &actual).unwrap();
        }
        let expected = fs::read_to_string(&golden).unwrap();
        assert_eq!(actual, expected, "{rel} differs from {}", golden.display());
    }
    assert!(
        out.contains("Drew contracts/orders.md (entity map 4 entities)."),
        "{out}"
    );
    assert!(
        out.contains("Drew product/architecture.md (the whole product 3 nodes"),
        "{out}"
    );
}

#[test]
fn the_same_files_draw_the_same_bytes_and_a_second_run_changes_nothing() {
    let first = coffee_repo();
    let second = coffee_repo();
    assert_eq!(draw(first.path(), false).0, 0);
    assert_eq!(draw(second.path(), false).0, 0);
    let drawn: Vec<String> = DRAWN_FILES.iter().map(|f| read(first.path(), f)).collect();
    for (rel, text) in DRAWN_FILES.iter().zip(&drawn) {
        assert_eq!(
            &read(second.path(), rel),
            text,
            "{rel} differs between copies"
        );
    }

    let (code, out) = draw(first.path(), false);
    assert_eq!(code, 0);
    assert!(!out.contains("Drew "), "second run wrote files:\n{out}");
    for (rel, text) in DRAWN_FILES.iter().zip(&drawn) {
        assert_eq!(&read(first.path(), rel), text, "second run changed {rel}");
    }
    let (code, out) = draw(first.path(), true);
    assert_eq!(code, 0, "{out}");
    assert!(out.lines().all(|l| l.starts_with("Up to date: ")), "{out}");
}

#[test]
fn check_writes_nothing_and_exits_1_after_a_table_edit() {
    let repo = coffee_repo();
    assert_eq!(draw(repo.path(), false).0, 0);
    let path = repo.path().join("contracts/orders.md");
    let edited = read(repo.path(), "contracts/orders.md").replace(
        "| size | text | yes | Submitted size, even when it is unavailable. |",
        "| size | text | yes | Submitted size, even when it is unavailable. |\n| note | text | no | Free text. |",
    );
    fs::write(&path, &edited).unwrap();

    let (code, out) = draw(repo.path(), true);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("Out of date: contracts/orders.md"), "{out}");
    assert!(out.contains("Up to date: contracts/tickets.md"), "{out}");
    assert!(out.contains("Fix: run `pdd product draw`."), "{out}");
    assert_eq!(read(repo.path(), "contracts/orders.md"), edited);

    assert_eq!(draw(repo.path(), false).0, 0);
    assert!(read(repo.path(), "contracts/orders.md").contains("    text note\n"));
    assert_eq!(draw(repo.path(), true).0, 0);
}

#[test]
fn relationships_come_from_rules_links_in_this_file_and_across_files() {
    let repo = coffee_repo();
    assert_eq!(draw(repo.path(), false).0, 0);
    let orders = read(repo.path(), "contracts/orders.md");
    assert!(orders.contains("  Order }o--|| OrderRequest : \"id\"\n"));
    assert!(orders.contains("  Order }o--|| MenuEntry : \"drink\"\n"));
    assert!(orders.contains("  OrderView }o--|| Order : \"id\"\n"));
    let tickets = read(repo.path(), "contracts/tickets.md");
    assert!(tickets.contains("  Ticket }o--|| Order : \"id\"\n"));
    assert!(tickets.contains("  TicketQueue }o--|| Ticket : \"waiting\"\n"));
}

const PEOPLE_BEFORE: &str =
    "# Shop\r\n\r\nIntro written by people.\r\n\r\n## Overview\r\n\r\nKept as is.\r\n\r\n";
const PEOPLE_AFTER: &str = "## Journeys\r\n\r\n```text\r\n## not a heading\r\n```\r\n\r\n### J1\r\n\r\nStep one.\r\n\r\n## Design rules\r\n\r\n- One writer per key.\r\n- No trailing newline";

#[test]
fn people_text_outside_the_drawn_sections_is_kept_byte_for_byte() {
    let repo = coffee_repo();
    let original = format!(
        "{PEOPLE_BEFORE}## The whole product\r\n\r\nold picture\r\n\r\n## Inside each part\r\n\r\n### old\r\n\r\n## Saved data\r\n\r\nold\r\n\r\n{PEOPLE_AFTER}"
    );
    fs::write(repo.path().join("product/architecture.md"), &original).unwrap();
    let orders_before = read(repo.path(), "contracts/orders.md");

    assert_eq!(draw(repo.path(), false).0, 0);
    let drawn = read(repo.path(), "product/architecture.md");
    assert!(drawn.starts_with(&format!(
        "{PEOPLE_BEFORE}## The whole product\r\n\r\n*Drawn by PDD"
    )));
    assert!(
        drawn.ends_with(&format!("\r\n\r\n{PEOPLE_AFTER}")),
        "{drawn}"
    );
    assert!(!drawn.contains("old picture"));
    assert!(drawn.contains("\r\n### barista\r\n"));

    let orders = read(repo.path(), "contracts/orders.md");
    let records = orders_before.find("## Records").unwrap();
    assert_eq!(
        &orders[orders.find("## Records").unwrap()..],
        &orders_before[records..]
    );
    assert!(orders.starts_with(
        "# Orders\n\n## Entity map\n\n*Drawn by PDD from [the tables below](#records).*\n"
    ));
}

#[test]
fn missing_sections_are_added_in_order_and_a_missing_file_is_created() {
    let repo = coffee_repo();
    let arch = repo.path().join("product/architecture.md");
    fs::write(
        &arch,
        "# Shop\n\n## Inside each part\n\nold\n\n## Design rules\n\n- Mine.\n",
    )
    .unwrap();
    let tickets = repo.path().join("contracts/tickets.md");
    let text = read(repo.path(), "contracts/tickets.md")
        .replace("## Entity map\n\n> To be drawn by PDD (W6)\n\n", "");
    fs::write(&tickets, &text).unwrap();

    assert_eq!(draw(repo.path(), false).0, 0);
    let drawn = read(repo.path(), "product/architecture.md");
    let at = |h: &str| {
        drawn
            .find(h)
            .unwrap_or_else(|| panic!("{h} missing:\n{drawn}"))
    };
    assert!(at("## The whole product") < at("## Inside each part"));
    assert!(at("## Inside each part") < at("## Saved data"));
    assert!(at("## Saved data") < at("## Design rules"));
    assert!(drawn.ends_with("## Design rules\n\n- Mine.\n"));
    let tickets_drawn = read(repo.path(), "contracts/tickets.md");
    assert!(
        tickets_drawn.find("## Entity map").unwrap() < tickets_drawn.find("## Records").unwrap()
    );

    fs::remove_file(&arch).unwrap();
    assert_eq!(draw(repo.path(), false).0, 0);
    let created = read(repo.path(), "product/architecture.md");
    assert!(created.starts_with("# Architecture\n\n## The whole product\n"));
    assert!(created.contains("## Journeys\n\n*Written by people.*"));
    assert!(created.contains("## Design rules\n\n*Written by people.*"));
}

#[test]
fn a_lone_carriage_return_leaves_the_file_unchanged_with_a_warning() {
    let repo = coffee_repo();
    let path = repo.path().join("contracts/tickets.md");
    let text = read(repo.path(), "contracts/tickets.md").replace("# Tickets\n", "# Tickets\r\r\n");
    fs::write(&path, &text).unwrap();
    let (code, out) = draw(repo.path(), false);
    assert_eq!(code, 0, "{out}");
    assert!(
        out.contains("Warning: contracts/tickets.md: it has a lone carriage return"),
        "{out}"
    );
    assert_eq!(read(repo.path(), "contracts/tickets.md"), text);
}

#[test]
fn files_without_entity_tables_or_an_entity_map_heading_are_not_drawn() {
    let contracts = BTreeMap::new();
    assert!(draw_entity_map(
        "contracts/api.md",
        "# API\n\n### $contract Thing\n\n```json\n{}\n```\n",
        &contracts
    )
    .is_none());
    let drawn = draw_entity_map(
        "contracts/api.md",
        "# API\n\n## Entity map\n\nTo be drawn\n",
        &contracts,
    )
    .unwrap()
    .unwrap();
    assert_eq!(
        drawn.text,
        "# API\n\n## Entity map\n\n*Drawn by PDD from the tables below.*\n\nNo entity tables yet.\n"
    );
}

#[test]
fn unknown_columns_empty_rules_and_nested_rows_are_read() {
    let text = "# T\n\n## Records\n\n### Item\nWriter: a.\n\n| Field | Note | Type | Rules |\n|---|---|---|---|\n| id | x | text |  |\n| tags[].name | x | text | [Item](#item) |\n| owner |  |  | Owned by [Item](#item). |\n";
    let drawn = draw_entity_map("contracts/t.md", text, &BTreeMap::new())
        .unwrap()
        .unwrap();
    assert!(
        drawn
            .text
            .contains("  Item {\n    text id\n    any owner\n  }\n"),
        "{}",
        drawn.text
    );
    assert!(drawn.text.contains("  Item }o--|| Item : \"owner\"\n"));
    assert!(!drawn.text.contains("text tags"));
    assert!(drawn
        .text
        .contains("  Item }o--|| Item : \"tags[].name\"\n"));
    assert!(drawn.text.find("## Entity map").unwrap() < drawn.text.find("## Records").unwrap());
}

fn part(name: &str) -> GraphPart {
    GraphPart {
        name: name.to_string(),
        folder: format!("prompts/{name}"),
        description: format!("The {name} part."),
    }
}

fn boundary(from: &str, to: &str, line: usize) -> GraphBoundary {
    GraphBoundary {
        from: from.to_string(),
        to: to.to_string(),
        what_crosses: "calls".to_string(),
        contract: String::new(),
        line,
        contract_links: Vec::new(),
    }
}

fn big_graph(keys: usize) -> ArchGraph {
    let names = ["alpha", "beta", "gamma", "trust"];
    let mut boundaries = Vec::new();
    for (i, n) in names.iter().enumerate().take(3) {
        boundaries.push(boundary(n, "trust", i * 2 + 1));
        boundaries.push(boundary(n, "trust", i * 2 + 2));
    }
    boundaries.push(boundary("alpha", "beta", 20));
    boundaries.push(boundary("operator", "alpha", 21));
    ArchGraph {
        schema: ARCH_GRAPH_SCHEMA,
        nodes: vec![GraphNode {
            id: "prompts/alpha/a.prompt.md".to_string(),
            kind: "prompt",
            part: Some("alpha".to_string()),
            display_name: Some("a".to_string()),
            title: None,
            summary: Some("Does a | b.".to_string()),
            native_only: false,
        }],
        edges: Vec::new(),
        parts: names.iter().map(|n| part(n)).collect(),
        boundaries,
        world_writers: (0..keys)
            .map(|i| GraphWorldWriter {
                key: format!("key_{i:02}"),
                writer: "alpha".to_string(),
                part: Some("alpha".to_string()),
                records: vec![GraphLink {
                    path: format!("contracts/topic_{}.md", i % 3),
                    anchor: Some(format!("rec{i}")),
                }],
                line: i + 1,
            })
            .collect(),
        architecture_docs: Vec::new(),
        warnings: Vec::new(),
    }
}

#[test]
fn shared_services_and_repeated_rows_become_one_arrow() {
    let graph = big_graph(2);
    let inputs = DrawInputs {
        graph: &graph,
        texts: BTreeMap::new(),
    };
    let drawn = draw_architecture(&inputs, None).unwrap();
    assert!(
        drawn.text.contains("  every -.->|\"3 parts\"| p_trust\n"),
        "{}",
        drawn.text
    );
    assert!(!drawn.text.contains("p_alpha --> p_trust"));
    assert!(drawn.text.contains("  p_alpha --> p_beta\n"));
    assert!(drawn.text.contains("  x_operator([\"operator\"])\n"));
    assert!(drawn
        .text
        .contains("| [a](../prompts/alpha/a.prompt.md) | Does a \\| b. |"));
    assert_eq!(drawn.summary[0], "the whole product 6 nodes");
}

#[test]
fn big_pictures_zoom_out_to_the_part_level() {
    let graph = big_graph(45);
    let inputs = DrawInputs {
        graph: &graph,
        texts: BTreeMap::new(),
    };
    let drawn = draw_architecture(&inputs, None).unwrap();
    assert!(
        drawn.summary.last().unwrap().ends_with("at part level"),
        "{:?}",
        drawn.summary
    );
    assert!(drawn
        .text
        .contains("  w_alpha -->|\"15 keys\"| f_contracts_topic_0_md\n"));
    assert!(drawn.text.contains("    k_all[(\"45 saved keys\")]\n"));
    assert!(drawn
        .text
        .contains("| key_44 | [rec44](../contracts/topic_2.md#rec44) |"));
    assert!(!drawn.text.contains("k_key_44[("));

    let small = big_graph(30);
    let inputs = DrawInputs {
        graph: &small,
        texts: BTreeMap::new(),
    };
    let drawn = draw_architecture(&inputs, None).unwrap();
    assert!(!drawn.summary.last().unwrap().ends_with("at part level"));
    assert!(drawn.text.contains("    k_key_29[(\"key_29\")]\n"));
}

/// Draw, then a second run and `--check` must find nothing to change.
fn assert_stable(root: &Path) -> String {
    let (code, out) = draw(root, false);
    assert_eq!(code, 0, "{out}");
    let drawn = read(root, "product/architecture.md");
    let (code, out) = draw(root, false);
    assert_eq!(code, 0, "{out}");
    assert!(!out.contains("Drew "), "second run wrote files:\n{out}");
    assert_eq!(read(root, "product/architecture.md"), drawn);
    let (code, out) = draw(root, true);
    assert_eq!(code, 0, "{out}");
    drawn
}

#[test]
fn sections_appended_at_the_end_of_the_file_are_stable() {
    let cases: [(&str, &str); 5] = [
        (
            "# Architecture\n\nNotes by people.\n",
            "# Architecture\n\nNotes by people.\n\n## The whole product\n\n",
        ),
        (
            "# Architecture\n\n## The whole product\n\nold\n",
            "# Architecture\n\n## The whole product\n\n*Drawn by PDD",
        ),
        ("", "## The whole product\n\n*Drawn by PDD"),
        (
            "# Architecture\n\nNo final newline.",
            "# Architecture\n\nNo final newline.\n\n## The whole product\n\n",
        ),
        (
            "# Architecture\r\n\r\nNotes.",
            "# Architecture\r\n\r\nNotes.\r\n\r\n## The whole product\r\n\r\n",
        ),
    ];
    for (original, start) in cases {
        let repo = coffee_repo();
        fs::write(repo.path().join("product/architecture.md"), original).unwrap();
        let drawn = assert_stable(repo.path());
        assert!(drawn.starts_with(start), "{original:?} gave:\n{drawn}");
        let at = |h: &str| {
            drawn
                .find(h)
                .unwrap_or_else(|| panic!("{h} missing:\n{drawn}"))
        };
        assert!(at("## The whole product") < at("## Inside each part"));
        assert!(at("## Inside each part") < at("## Saved data"));
        assert!(
            !drawn.contains("\n\n\n"),
            "{original:?} gave extra blank lines:\n{drawn}"
        );
        let eol = if original.contains('\r') {
            "\r\n"
        } else {
            "\n"
        };
        assert!(drawn.ends_with(&format!("|{eol}")) && !drawn.ends_with(&format!("{eol}{eol}")));
    }
}

#[test]
fn html_comments_holding_heading_lines_stay_whole() {
    let repo = coffee_repo();
    let saved_comments = "<!--\n## Journeys\nDraft notes.\n-->\n\n<!-- ## Design rules -->";
    let original = format!(
        "# Shop\n\n<!-- ## Saved data -->\n\n## The whole product\n\nold\n\n## Inside each part\n\nold\n<!-- keep me --> \nmore old\n\n## Saved data\n\nold\n{saved_comments}\n\n```text\n<!--\n```\n\n## Design rules\n\n- Mine.\n"
    );
    fs::write(repo.path().join("product/architecture.md"), &original).unwrap();
    // assert_stable draws, then checks a second run and --check change nothing.
    let drawn = assert_stable(repo.path());
    assert!(drawn.starts_with("# Shop\n\n<!-- ## Saved data -->\n\n## The whole product\n\n*Drawn"));
    // Comments in a drawn body come back byte for byte, in order, right
    // after the drawing.
    assert!(
        drawn.contains("|\n\n<!-- keep me --> \n\n## Saved data\n"),
        "{drawn}"
    );
    assert!(
        drawn.ends_with(&format!(
            "|\n\n{saved_comments}\n\n## Design rules\n\n- Mine.\n"
        )),
        "{drawn}"
    );
    assert!(!drawn.contains("old\n"), "{drawn}");
}

#[test]
fn an_unclosed_comment_before_a_drawn_place_refuses_the_file() {
    let repo = coffee_repo();
    let path = repo.path().join("product/architecture.md");
    let original = "# Shop\n\n## The whole product\n\nold\n\n## Inside each part\n\nold\n\n## Saved data\n\nold\n<!-- todo\n\n## Design rules\n\n- Mine.\n";
    fs::write(&path, original).unwrap();
    let (code, out) = draw(repo.path(), false);
    assert_eq!(code, 0, "{out}");
    assert!(
        out.contains(
            "Warning: product/architecture.md: line 14 opens an HTML comment that is never closed"
        ),
        "{out}"
    );
    assert_eq!(read(repo.path(), "product/architecture.md"), original);

    // An unclosed comment after every drawn place hides nothing PDD writes.
    let after = "# Shop\n\n## The whole product\n\nold\n\n## Inside each part\n\nold\n\n## Saved data\n\nold\n\n## Design rules\n\n<!-- todo\n- Mine.\n";
    fs::write(&path, after).unwrap();
    let drawn = assert_stable(repo.path());
    assert!(drawn.ends_with("## Design rules\n\n<!-- todo\n- Mine.\n"));
}

#[test]
fn source_links_point_to_the_heading_the_graph_read() {
    let repo = coffee_repo();
    assert_eq!(draw(repo.path(), false).0, 0);
    let drawn = read(repo.path(), "product/architecture.md");
    assert!(drawn.contains("[map.md](map.md#parts)"));
    assert!(drawn.contains("[plan.md](plan.md#boundaries)"));
    assert!(drawn
        .contains("*Drawn by PDD from [who writes what](../contracts/world.md#who-writes-what).*"));

    let world = repo.path().join("contracts/world.md");
    let text = read(repo.path(), "contracts/world.md");
    fs::write(&world, text.replace("## Who writes what", "## Saved keys")).unwrap();
    assert_eq!(draw(repo.path(), false).0, 0);
    let drawn = read(repo.path(), "product/architecture.md");
    assert!(
        drawn.contains("*Drawn by PDD from [who writes what](../contracts/world.md#saved-keys).*"),
        "{drawn}"
    );

    let no_heading: String = text
        .lines()
        .filter(|l| !l.starts_with('#'))
        .map(|l| format!("{l}\n"))
        .collect();
    fs::write(&world, no_heading).unwrap();
    assert_eq!(draw(repo.path(), false).0, 0);
    let drawn = read(repo.path(), "product/architecture.md");
    assert!(
        drawn.contains("*Drawn by PDD from [who writes what](../contracts/world.md).*"),
        "{drawn}"
    );
}
