use pdd_core::graph::product::{parse_boundaries, parse_parts};
use serde_json::json;

#[test]
fn boundary_reference_cells_preserve_order_and_deduplicate() {
    let one = [
        "contracts/one.md",
        "`./contracts/one.md#terms`",
        "[one](../contracts/one.md \"Terms\")",
        "[one](<../contracts/one.md#terms>)",
    ];
    let two = [
        "contracts/two.md#terms",
        "`contracts/two.md`",
        "[two](../contracts/two.md#terms)",
    ];
    for first in one {
        for second in two {
            for (left, right, expected) in [
                (first, second, ["contracts/one.md", "contracts/two.md"]),
                (second, first, ["contracts/two.md", "contracts/one.md"]),
            ] {
                for separator in [", ", " ", "; "] {
                    for suffix in ["", "."] {
                        let cell = format!(
                            "{left}{separator}{right}{suffix}, [repeat](../contracts/one.md#detail)"
                        );
                        let plan = format!(
                            "## Boundaries\n\n| From | To | Contract |\n| --- | --- | --- |\n| part-a | part-b | {cell} |\n"
                        );
                        let row = serde_json::to_value(&parse_boundaries(&plan)[0]).unwrap();
                        assert_eq!(row["contract"], expected[0], "{cell}");
                        assert_eq!(row["contracts"], json!(expected), "{cell}");
                    }
                }
            }
        }
    }
}

#[test]
fn boundary_reference_cells_keep_legacy_shape_for_a_single_contract() {
    let plan = "## Boundaries\n\n| From | To | Contract |\n| --- | --- | --- |\n| part-a | part-b | contracts/one.md, [repeat](../contracts/one.md#terms) |\n| part-a | part-c | - |\n";
    let rows = serde_json::to_value(parse_boundaries(plan)).unwrap();
    assert_eq!(rows[0]["contract"], "contracts/one.md");
    assert!(rows[0].get("contracts").is_none());
    assert!(rows[1].get("contract").is_none());
    assert!(rows[1].get("contracts").is_none());
}

#[test]
fn parts_folder_cells_still_accept_single_non_markdown_paths() {
    for (cell, expected) in [
        ("part-a/", Some("part-a")),
        ("`./part-a`", Some("part-a")),
        ("[folder](part-a)", Some("part-a")),
        ("[folder](../part-a)", None),
        ("-", None),
    ] {
        let map = format!(
            "## Parts\r\n\r\n| Part | Folder |\r\n| --- | --- |\r\n| part-a | {cell} |\r\n"
        );
        assert_eq!(parse_parts(&map)[0].folder.as_deref(), expected, "{cell}");
    }
}
