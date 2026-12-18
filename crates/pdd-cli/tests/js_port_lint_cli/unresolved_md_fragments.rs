use super::*;

fn issue_4226_guide() -> String {
    format!(
        "# Project rules\n\n{}<a id=\"service-boundary\"></a>\n## Service scope\n\n{}\n### Small section\n\nTwo words.\n\n## Other notes\n\nEnd.\n",
        "Introductory text.\n".repeat(3700),
        "Required parent rule.\n".repeat(390),
    )
}

fn findings_for<'a>(doc: &'a Value, path: &str, code: &str) -> Vec<&'a Value> {
    doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["path"] == path && f["code"] == code)
        .collect()
}

#[test]
fn issue_4226_surfaces_unresolved_markdown_fragments_across_all_eight_cases() {
    let s = Sandbox::new();
    s.write("docs/guide.md", &issue_4226_guide());
    for (name, fragments) in [
        ("alias", vec!["service-boundary"]),
        ("child", vec!["small-section"]),
        (
            "alias_then_child",
            vec!["service-boundary", "small-section"],
        ),
        (
            "child_then_alias",
            vec!["small-section", "service-boundary"],
        ),
        (
            "missing_then_child",
            vec!["no-such-heading", "small-section"],
        ),
        ("heading_then_child", vec!["service-scope", "small-section"]),
        ("parent", vec!["service-scope"]),
        ("missing", vec!["no-such-heading"]),
    ] {
        let links = fragments
            .iter()
            .map(|x| format!("- [Section](../docs/guide.md#{x})"))
            .collect::<Vec<_>>()
            .join("\n");
        let text = format!(
            "# Synthetic section reference\n\nOutput: {name}.py\n\n## Dependencies\n\n{links}\n\n## Behavior\n\nReturn the number one.\n"
        );
        s.write(&format!("prompts/{name}.py.prompt.md"), &text);
    }

    let out = s.run(&["lint", "--no-git", "--json"]);
    assert_eq!(out.code, 1, "{out:?}");
    let doc = out.json();

    // Every unresolved fragment is reported at its exact 1-based line even when paired with a valid link.
    for (name, line, frag) in [
        ("alias", 7, "#service-boundary"),
        ("alias_then_child", 7, "#service-boundary"),
        ("child_then_alias", 8, "#service-boundary"),
        ("missing_then_child", 7, "#no-such-heading"),
        ("missing", 7, "#no-such-heading"),
    ] {
        let path = format!("prompts/{name}.py.prompt.md");
        let frag_hits = findings_for(&doc, &path, "unresolved-markdown-fragment");
        assert_eq!(frag_hits.len(), 1, "{path}: {doc}");
        assert_eq!(frag_hits[0]["severity"], "warn", "{path}: {doc}");
        assert_eq!(frag_hits[0]["line"], line, "{path}: {doc}");
        let msg = frag_hits[0]["message"].as_str().unwrap();
        assert!(msg.contains(frag), "{path}: {msg}");
        assert!(msg.contains("ATX H1-H6"), "{path}: {msg}");
        assert!(msg.contains("<a id=\"...\">"), "{path}: {msg}");

        // Partial matches also fall back to the full file (78,997 B) in cap accounting.
        let cap_hits = findings_for(&doc, &path, "referenced-contract-cap-exceeded");
        assert_eq!(cap_hits.len(), 1, "{path}: {doc}");
        assert!(
            cap_hits[0]["message"]
                .as_str()
                .unwrap()
                .contains("78,997 B"),
            "{path}: {}",
            cap_hits[0]
        );
    }

    // Valid links (single child, parent, and nested parent+child) produce zero findings.
    for name in ["child", "parent", "heading_then_child"] {
        let path = format!("prompts/{name}.py.prompt.md");
        let all: Vec<_> = doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|f| f["path"] == path)
            .collect();
        assert!(all.is_empty(), "{path}: {all:?}");
    }
}

#[test]
fn small_guide_body_link_whole_file_and_contract_anchor_deduplication() {
    let s = Sandbox::new();
    s.write(
        "docs/small.md",
        "# Small\n\n<a id=\"html-only\"></a>\n## Real heading\n\nHi.\n\nSetext\n------\n\nBody.\n",
    );
    s.write("contracts/orders.md", "# Orders\n\n### Order\n\nOne.\n");
    s.write("docs/big.md", &format!("# Big\n\n{}", "x".repeat(66_000)));
    s.write(
        "prompts/small.prompt.md",
        "# Small\n\n## Dependencies\n\n- [HTML](../docs/small.md#html-only)\n- [Setext](../docs/small.md#setext)\n\n## Behavior\n\nSee [prose](../docs/small.md#prose-typo) and [missing file](../docs/nope.md#x).\n",
    );
    s.write(
        "prompts/whole.prompt.md",
        "# Whole\n\n## Dependencies\n\n- [Big](../docs/big.md)\n",
    );
    s.write(
        "prompts/contract.prompt.md",
        "# Contract\n\n## Dependencies\n\n- [Missing](../contracts/orders.md#missing)\n",
    );

    let out = s.run(&["lint", "--no-git", "--json"]);
    assert_eq!(out.code, 1, "{out:?}");
    let doc = out.json();

    // Small guide (< 64 KiB): dep HTML-only, dep setext, and body typo all warn; nonexistent non-dep doc is skipped.
    let small_hits = findings_for(
        &doc,
        "prompts/small.prompt.md",
        "unresolved-markdown-fragment",
    );
    assert_eq!(small_hits.len(), 3, "{small_hits:?}");
    assert_eq!(small_hits[0]["line"], 5);
    assert_eq!(small_hits[1]["line"], 6);
    assert_eq!(small_hits[2]["line"], 10);
    assert!(
        findings_for(&doc, "prompts/small.prompt.md", "broken-relative-link").is_empty(),
        "nonexistent non-dep ordinary doc must stay skipped: {doc}"
    );

    // Whole-file link preserves full-file cap check with no fragment finding.
    assert!(findings_for(
        &doc,
        "prompts/whole.prompt.md",
        "unresolved-markdown-fragment"
    )
    .is_empty());
    assert_eq!(
        findings_for(
            &doc,
            "prompts/whole.prompt.md",
            "referenced-contract-cap-exceeded"
        )
        .len(),
        1
    );

    // contracts/*.md dependency emits only contract-anchor-missing, never a duplicate unresolved-markdown-fragment.
    assert_eq!(
        findings_for(
            &doc,
            "prompts/contract.prompt.md",
            "contract-anchor-missing"
        )
        .len(),
        1,
        "{doc}"
    );
    assert!(
        findings_for(
            &doc,
            "prompts/contract.prompt.md",
            "unresolved-markdown-fragment"
        )
        .is_empty(),
        "must not duplicate contract-anchor-missing: {doc}"
    );
}
