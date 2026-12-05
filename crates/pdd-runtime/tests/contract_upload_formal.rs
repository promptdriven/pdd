use pdd_core::discovery::preflight::interface_findings;
use pdd_core::workspace::load_workspace_policy;
use pdd_runtime::client::archive::{capture_source, CaptureSourceOptions};
use pdd_runtime::client::contract_refs::{expand_source, ExpandFormat};
use std::fs;
use std::path::Path;
use std::process::Command;

const PROMPT: &str = "prompts/entry.prompt.md";
const CONTRACT: &str = "contracts/terms.md";

fn write(root: &Path, path: &str, text: &str) {
    let path = root.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn git(root: &Path, args: &[&str]) {
    let output = Command::new("git")
        .current_dir(root)
        .args(args)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn contract_upload_follows_selected_sections_and_honors_whole_file_fallbacks() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let doc = "# Title\n\n## Order_Items\nGood [nested](nested.md#child).\n\n### Details\nIncluded.\n\n## Other\nUnrelated [unused](unused.md).\n";
    write(root, CONTRACT, doc);
    write(
        root,
        "contracts/nested.md",
        "# Nested\n\n### Child\nSelected\n\n### Sibling\nExcluded\n",
    );
    write(root, "contracts/unused.md", "# Unused\n");
    git(root, &["init", "-q"]);
    for (link, extra, pinned, whole) in [
        ("#order_items", "", false, false),
        ("#details", "", false, false),
        ("#order_items", "", true, true),
        ("#does-not-exist", "", false, true),
        (
            "#order_items",
            "[Missing](../contracts/terms.md#does-not-exist)",
            false,
            true,
        ),
        ("#details", "[All](../contracts/terms.md)", false, true),
        ("#details", "Use `contract.read_section`.", false, true),
        ("#details", "Use `contract.list_sections`.", false, true),
    ] {
        write(
            root,
            PROMPT,
            &format!("# Entry\n\n## Dependencies\n\n[Terms](../{CONTRACT}{link})\n{extra}\n"),
        );
        git(root, &["add", "."]);
        let paths = if pinned {
            vec![PROMPT.into(), CONTRACT.into()]
        } else {
            vec![PROMPT.into()]
        };
        let source = capture_source(
            root,
            &CaptureSourceOptions {
                extra_paths: &paths,
                ..Default::default()
            },
        )
        .unwrap();
        let contract = source
            .sources()
            .iter()
            .find(|f| f.path() == CONTRACT)
            .unwrap();
        let contract = std::str::from_utf8(contract.bytes()).unwrap();
        assert_eq!(contract.contains("Unrelated"), whole, "{link} {extra}");
        assert!(contract.starts_with("# Title") && contract.contains("Included."));
        assert_eq!(
            source
                .sources()
                .iter()
                .any(|f| f.path() == "contracts/unused.md"),
            whole && !extra.contains("contract.")
        );
        if link == "#order_items" && !whole {
            let nested = source
                .sources()
                .iter()
                .find(|f| f.path() == "contracts/nested.md")
                .unwrap();
            assert!(!std::str::from_utf8(nested.bytes())
                .unwrap()
                .contains("Excluded"));
        }
    }
}

#[test]
fn contract_cap_counts_utf8_and_toc_bytes_at_the_boundary() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let visible = [PROMPT.to_owned(), CONTRACT.to_owned()]
        .into_iter()
        .collect();
    let workspace = load_workspace_policy(root).unwrap();
    for (selector, bytes, exceeds) in [
        ("", 65_535, false),
        ("", 65_536, false),
        ("", 65_537, true),
        ("#small", 65_537, false),
        ("#missing", 65_537, true),
        ("#large", 65_320, true),
    ] {
        let header = "# Title\n\n## Small\nShort.\n\n## Large\n";
        let body_bytes = bytes - header.len();
        let text = format!(
            "{header}{}{}",
            "é".repeat(body_bytes / 2),
            "x".repeat(body_bytes % 2)
        );
        write(root, CONTRACT, &text);
        write(
            root,
            PROMPT,
            &format!("# Entry\n\n## Dependencies\n\n[Terms](../{CONTRACT}{selector})\n"),
        );
        let findings = interface_findings(root, &visible, &workspace, &[PROMPT.to_string()]);
        assert_eq!(
            findings
                .iter()
                .any(|p| p.code() == "referenced-contract-cap-exceeded"),
            exceeds,
            "{selector} {bytes} {findings:?}"
        );
    }
}

#[test]
fn schema_expansion_allows_atx_whitespace_only_for_h3_records() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let source = r#"{"$contract":"contracts/terms.md#record"}"#;
    for (heading, ok) in [
        ("### Record", true),
        ("   ###\tRecord ###", true),
        ("    ### Record", false),
        ("## Record", false),
        ("#### Record", false),
    ] {
        write(
            root,
            CONTRACT,
            &format!("{heading}\n```json\n{{\"type\":\"object\"}}\n```\n"),
        );
        let result = expand_source(root, "schema.json", source, ExpandFormat::JsonSchema);
        assert_eq!(result.is_ok(), ok, "{heading}");
    }
}

#[test]
fn binding_inventory_readers_share_the_inclusive_one_mib_limit() {
    use pdd_core::discovery::discover_project;
    use pdd_core::ownership::changed_map::{analyze_changed_map, ChangedMapRequest};
    use pdd_runtime::check::binding_plan::build_binding_coverage;

    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    write(root, PROMPT, "# Entry\n");
    write(root, "src/entry.rs", "fn main() {}\n");
    git(root, &["init", "-q"]);
    let files = ["src/entry.rs".to_owned()];
    let inventory = r#"{"schema_version":"pdd.bindings.v1","modules":[{"module":"src/entry.rs","prompt":"prompts/entry.prompt.md"}]}"#;
    for (length, accepted) in [(65_537, true), (1_048_576, true), (1_048_577, false)] {
        let payload = format!("{inventory}{}", " ".repeat(length - inventory.len()));
        write(root, "pdd-bindings.json", &payload);
        git(root, &["add", "."]);
        let project = discover_project(root, true).unwrap();
        assert_eq!(
            build_binding_coverage(root, &project, &[])["available"],
            accepted
        );
        let changed = analyze_changed_map(ChangedMapRequest {
            cwd: root,
            files: &files,
            from: None,
            all: false,
            branch: false,
        });
        assert_eq!(changed.ok(), accepted, "{length}: {:?}", changed.error());
    }
}

#[test]
fn projected_j0_contracts_keep_original_section_boundaries() {
    use pdd_core::discovery::contract_sections::MarkdownSections;

    let cases = [
        (
            "world.md",
            "Update rules",
            "update-rules",
            "Records",
            "projects",
        ),
        (
            "server-agents.md",
            "Run start and end",
            "run-start-and-end",
            "Reading",
            "records_query",
        ),
        (
            "server-api.md",
            "Run and restart",
            "run-and-restart",
            "Lookups and the page",
            "person_history_in",
        ),
    ];
    for (file, first, first_anchor, boundary, detached) in cases {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let second = "prompts/other.prompt.md";
        let contract = format!("contracts/{file}");
        for (prompt, selector) in [(PROMPT, first_anchor), (second, detached)] {
            write(
                root,
                prompt,
                &format!("# Entry\n\n## Dependencies\n\n[Terms](../{contract}#{selector})\n"),
            );
        }
        let terms = format!(
            "# Terms\n\n## {first}\n{}\n\n## Unrelated\nAn omitted sibling.\n\n## {boundary}\nThis unselected body stays local.\n\n### {detached}\n{}\n",
            "a".repeat(7_000),
            "b".repeat(60_000),
        );
        write(root, &contract, &terms);
        git(root, &["init", "-q"]);
        git(root, &["add", "."]);

        let output = tempfile::tempdir().unwrap();
        let captured = capture_source(
            root,
            &CaptureSourceOptions {
                extra_paths: &[PROMPT.to_owned(), second.to_owned()],
                ..Default::default()
            },
        )
        .unwrap();
        let mut visible = std::collections::HashSet::new();
        for file in captured.sources() {
            write(
                output.path(),
                file.path(),
                std::str::from_utf8(file.bytes()).unwrap(),
            );
            visible.insert(file.path().to_owned());
        }
        let workspace = load_workspace_policy(output.path()).unwrap();
        let problems = interface_findings(
            output.path(),
            &visible,
            &workspace,
            &[PROMPT.to_owned(), second.to_owned()],
        );
        assert!(
            !problems
                .iter()
                .any(|problem| problem.code() == "referenced-contract-cap-exceeded"),
            "{file}: {problems:?}"
        );

        let projected = fs::read_to_string(output.path().join(contract)).unwrap();
        assert!(
            projected.contains(&format!("## {boundary}\n\n### {detached}")),
            "{file}"
        );
        assert!(
            !projected.contains("This unselected body stays local."),
            "{file}"
        );
        assert!(!projected.contains("## Unrelated"), "{file}");
        for anchor in [first_anchor, detached] {
            let selectors = [anchor.to_string()];
            assert_eq!(
                MarkdownSections::new(&projected)
                    .extract(&selectors, false)
                    .text,
                MarkdownSections::new(&terms)
                    .extract(&selectors, false)
                    .text,
                "{file}#{anchor}",
            );
        }
    }
}

/// Each heading's parent in an ATX outline, keyed by heading line.
fn parents(text: &str) -> Vec<(String, Option<String>)> {
    let mut open = Vec::<(usize, String)>::new();
    let mut out = Vec::new();
    for line in text.lines().filter(|line| line.starts_with('#')) {
        let level = line.chars().take_while(|c| *c == '#').count();
        while open.last().is_some_and(|(l, _)| *l >= level) {
            open.pop();
        }
        out.push((line.to_owned(), open.last().map(|(_, h)| h.clone())));
        open.push((level, line.to_owned()));
    }
    out
}

#[test]
fn projected_sections_never_nest_under_a_wrong_parent() {
    use pdd_core::discovery::contract_sections::project_contract;

    let body = |name: &str| format!("Text under {name} {}\n", "x".repeat(200));
    let cases = [
        (
            "rv-h4-then-h3",
            vec![
                "# Title",
                "## Q",
                "### Q1",
                "## A",
                "### M",
                "#### Deep",
                "## B",
                "### N",
                "## C",
            ],
            vec!["q", "deep", "n"],
            vec![
                ("# Title", None),
                ("## Q", Some("# Title")),
                ("### Q1", Some("## Q")),
                ("## A", Some("# Title")),
                ("#### Deep", Some("## A")),
                ("## B", Some("# Title")),
                ("### N", Some("## B")),
            ],
        ),
        (
            "rv-preamble-h1",
            vec!["## Pre", "# Title", "## X", "### Y", "## Z"],
            vec!["pre", "y"],
            vec![
                ("## Pre", None),
                ("# Title", None),
                ("### Y", Some("# Title")),
            ],
        ),
        (
            "rv-h1-after-all",
            vec!["## P", "## Q", "### R", "# T", "## S"],
            vec!["p", "r"],
            vec![("## P", None), ("## Q", None), ("### R", Some("## Q"))],
        ),
        (
            "rv-second-h1",
            vec!["# One", "## Skip", "# Two", "## Kept"],
            vec!["kept"],
            vec![("# One", None), ("# Two", None), ("## Kept", Some("# Two"))],
        ),
    ];
    for (name, headings, selectors, want) in cases {
        let text: String = headings
            .iter()
            .map(|h| format!("{h}\n{}\n", body(h)))
            .collect();
        let selectors: Vec<String> = selectors.iter().map(|s| s.to_string()).collect();
        let projected = project_contract(&text, &selectors).expect(name);
        let want: Vec<_> = want
            .iter()
            .map(|(h, p)| (h.to_string(), p.map(str::to_owned)))
            .collect();
        assert_eq!(parents(&projected), want, "{name}:\n{projected}");
    }
}
