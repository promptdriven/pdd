use pdd_lint::rules::prompt_rules::collect_markdown_integrity_findings;
use pdd_lint::runner::{run_local_lint_buffered_with_opts, LocalLintOptions, LocalLintRequest};
use pdd_lint::ui::svg_xml::validate_svg_xml_all;
use serde_json::{json, Value};
use std::fs;
use std::path::Path;

fn write(root: &Path, rel: &str, text: &str) {
    let full = root.join(rel);
    fs::create_dir_all(full.parent().unwrap()).unwrap();
    fs::write(full, text).unwrap();
}

fn lint_opts(root: &Path, words: &[&str], contracts_only: bool) -> (i32, Value) {
    let owned: Vec<String> = words.iter().map(|s| (*s).to_string()).collect();
    let mut req = LocalLintRequest::new(root, &owned);
    req.json = true;
    let opts = LocalLintOptions {
        contracts_only,
        ..Default::default()
    };
    let (mut stdout, mut stderr) = (String::new(), String::new());
    let code = run_local_lint_buffered_with_opts(&req, opts, &mut stdout, &mut stderr);
    let doc: Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("invalid lint json: {e}\nstdout:\n{stdout}\nstderr:\n{stderr}"));
    (code, doc)
}

fn lint(root: &Path, words: &[&str]) -> (i32, Value) {
    lint_opts(root, words, false)
}

fn findings_with_code<'a>(doc: &'a Value, code: &str) -> Vec<&'a Value> {
    doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == code)
        .collect()
}

#[test]
fn unbound_multi_port_calls_warns_without_breaking_bound_or_zero_call_scenarios() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let prompt = r#"# Task Manager

Keeps a personal to-do list across CLI runs.

## Commands

Entry: main({ argv })

| Command | Takes | Returns | Calls |
|---|---|---|---|
| `main` | `{ argv: string[] }` | `{ exit_code: int, stdout: string, stderr: string }` | `tasks.load`, `tasks.save` |

## External ports

- `tasks.load`
- `tasks.save`
"#;
    let story =
        "# Manage tasks\n\n## Acceptance criteria\n\n1. **add-task** Adding a task saves it.\n";
    write(root, "prompts/task-manager.prompt.md", prompt);
    write(root, "user_stories/manage_tasks.md", story);

    // 1. Neither tasks.load nor tasks.save bound -> emits unbound-multi-port-calls warning (exit 0).
    let unbound_all = json!({
        "entry_path": "prompts/task-manager.prompt.md",
        "steps": [{
            "id": "add",
            "op": "main",
            "input": {"argv": ["add", "Buy milk"]},
            "checks": {"add-task": [["result", "/exit_code", "=", 0]]}
        }]
    });
    write(root, "tests/manage_tasks.json", &unbound_all.to_string());
    let (code1, doc1) = lint(root, &[]);
    assert_eq!(code1, 0, "multi-port unbound should be a warning: {doc1}");
    let warns1 = findings_with_code(&doc1, "unbound-multi-port-calls");
    assert_eq!(warns1.len(), 1, "expected 1 warning: {doc1}");
    assert_eq!(warns1[0]["severity"], "warn");
    let msg1 = warns1[0]["message"].as_str().unwrap();
    assert!(msg1.contains("tasks.load"), "{msg1}");
    assert!(msg1.contains("tasks.save"), "{msg1}");

    // 2. Unrelated simulation binding (0 of the operation's declared ports bound) -> still warns.
    let unrelated_bound = json!({
        "entry_path": "prompts/task-manager.prompt.md",
        "initial_world": {"kv": {"tasks": []}},
        "simulation": {"other.port": "kv.get(/kv, key=/key)"},
        "steps": [{
            "id": "add",
            "op": "main",
            "input": {"argv": ["add", "Buy milk"]},
            "checks": {"add-task": [["result", "/exit_code", "=", 0]]}
        }]
    });
    write(
        root,
        "tests/manage_tasks.json",
        &unrelated_bound.to_string(),
    );
    let (code2a, doc2a) = lint(root, &[]);
    assert_eq!(code2a, 0, "{doc2a}");
    let warns2a = findings_with_code(&doc2a, "unbound-multi-port-calls");
    assert_eq!(warns2a.len(), 1, "{doc2a}");
    let msg2a = warns2a[0]["message"].as_str().unwrap();
    assert!(
        msg2a.contains("tasks.load") && msg2a.contains("tasks.save"),
        "{msg2a}"
    );

    // 2b. Partial binding for a read-only branch (tasks.load bound, tasks.save unused) -> no false-positive noise.
    let partial_bound = json!({
        "entry_path": "prompts/task-manager.prompt.md",
        "initial_world": {"kv": {"tasks": []}},
        "simulation": {"tasks.load": "kv.get(/kv, key=/key)"},
        "steps": [{
            "id": "list",
            "op": "main",
            "input": {"argv": ["list"]},
            "checks": {"add-task": [["result", "/exit_code", "=", 0]]}
        }]
    });
    write(root, "tests/manage_tasks.json", &partial_bound.to_string());
    let (code2, doc2) = lint(root, &[]);
    assert_eq!(code2, 0, "{doc2}");
    let warns2 = findings_with_code(&doc2, "unbound-multi-port-calls");
    assert!(
        warns2.is_empty(),
        "partial binding on a multi-branch operation must not false-positive: {doc2}"
    );

    // 3. Both ports bound -> zero warnings.
    let full_bound = json!({
        "entry_path": "prompts/task-manager.prompt.md",
        "initial_world": {"kv": {"tasks": []}},
        "simulation": {
            "tasks.load": "kv.get(/kv, key=/key)",
            "tasks.save": "kv.put(/kv, key=/key, value=/value)"
        },
        "steps": [{
            "id": "add",
            "op": "main",
            "input": {"argv": ["add", "Buy milk"]},
            "checks": {"add-task": [["result", "/exit_code", "=", 0]]}
        }]
    });
    write(root, "tests/manage_tasks.json", &full_bound.to_string());
    let (code3, doc3) = lint(root, &[]);
    assert_eq!(code3, 0, "{doc3}");
    assert!(
        findings_with_code(&doc3, "unbound-multi-port-calls").is_empty(),
        "bound multi-port scenario must have zero warnings: {doc3}"
    );

    // 4. Read-only branch binds tasks.load and forbids tasks.save via calls=0 -> zero warnings.
    let readonly_forbid = json!({
        "entry_path": "prompts/task-manager.prompt.md",
        "initial_world": {"kv": {"tasks": []}},
        "simulation": {"tasks.load": "kv.get(/kv, key=/key)"},
        "steps": [{
            "id": "list",
            "op": "main",
            "input": {"argv": ["list"]},
            "checks": {
                "add-task": [
                    ["result", "/exit_code", "=", 0],
                    ["calls", "tasks.save", "=", 0]
                ]
            }
        }]
    });
    write(
        root,
        "tests/manage_tasks.json",
        &readonly_forbid.to_string(),
    );
    let (code4, doc4) = lint(root, &[]);
    assert_eq!(code4, 0, "{doc4}");
    assert!(
        findings_with_code(&doc4, "unbound-multi-port-calls").is_empty(),
        "explicitly forbidden port should not warn: {doc4}"
    );
}

#[test]
fn product_map_missing_core_stories_warns_and_handles_later_slugs_and_contracts_mode() {
    // 1. Whole Pocket collapse: 6 CORE Stories mapped, only 1 Story file on disk -> warns for S1..S6 (not S7 LATER).
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let map = r#"# Pocket: map

Size: medium (6 CORE Stories, 1 part)

## Parts

| Part | Folder | What it is |
|---|---|---|
| phone | prompts/phone | Mobile client |

## Stories

| Id | Part | Story | Tag |
|---|---|---|---|
| S1 | phone | View paired computers | CORE |
| S2 | phone | Pair a new computer | CORE |
| S3 | phone | Start an agent run | CORE |
| S4 | phone | Approve a permission prompt | CORE |
| S5 | phone | Review pull requests | CORE |
| S6 | phone | Hide sensitive diffs | CORE |
| S7 | phone | Custom theme editor | LATER |
"#;
    write(root, "product/map.md", map);
    write(
        root,
        "prompts/phone/app.prompt.md",
        "# Phone\n\nShows paired computers.\n\n## Dependencies\n\nNone.\n",
    );
    write(
        root,
        "user_stories/dashboard.md",
        "# Dashboard\n\n## Acceptance criteria\n\n1. **open** Opens dashboard.\n",
    );

    let (code, doc) = lint(root, &[]);
    assert_eq!(code, 0, "{doc}");
    let warns = findings_with_code(&doc, "product-map-missing-core-stories");
    assert_eq!(
        warns.len(),
        1,
        "expected 1 missing CORE Stories warning: {doc}"
    );
    assert_eq!(warns[0]["severity"], "warn");
    assert_eq!(warns[0]["path"], "product/map.md");
    let msg = warns[0]["message"].as_str().unwrap();
    assert!(
        msg.contains("1 Story file(s) found for 6 CORE Stories"),
        "{msg}"
    );
    for id in ["S1", "S2", "S3", "S4", "S5", "S6"] {
        assert!(msg.contains(id), "expected {id} in {msg}");
    }
    assert!(
        !msg.contains("S7"),
        "LATER story S7 must not be reported: {msg}"
    );

    // 2. Partial ID-matched repo: S1 & S2 authored, S3 missing, S4 LATER -> warns only for S3.
    let dir2 = tempfile::tempdir().unwrap();
    let root2 = dir2.path();
    let map2 = r#"# Shop: map

## Stories

| Id | Part | Story | Tag |
|---|---|---|---|
| S1 | web | Sign in | CORE |
| S2 | web | Checkout | CORE |
| S3 | web | Refund | CORE |
| S4 | web | Gift cards | LATER |
"#;
    write(root2, "product/map.md", map2);
    write(
        root2,
        "user_stories/s1-sign-in.md",
        "# S1\n\n## Acceptance criteria\n\n1. **ok** Ok.\n",
    );
    write(
        root2,
        "user_stories/s2-checkout.md",
        "# S2\n\n## Acceptance criteria\n\n1. **ok** Ok.\n",
    );
    write(
        root2,
        "user_stories/extra-helper.md",
        "# Extra\n\n## Acceptance criteria\n\n1. **ok** Ok.\n",
    );
    let (_, doc2) = lint(root2, &[]);
    let warns2 = findings_with_code(&doc2, "product-map-missing-core-stories");
    assert_eq!(warns2.len(), 1, "{doc2}");
    let msg2 = warns2[0]["message"].as_str().unwrap();
    assert!(msg2.contains("missing: S3"), "{msg2}");
    assert!(
        !msg2.contains("S1") && !msg2.contains("S2") && !msg2.contains("S4"),
        "{msg2}"
    );

    // 3. Author S3 -> warning disappears!
    write(
        root2,
        "user_stories/s3-refund.md",
        "# S3\n\n## Acceptance criteria\n\n1. **ok** Ok.\n",
    );
    let (_, doc3) = lint(root2, &[]);
    assert!(
        findings_with_code(&doc3, "product-map-missing-core-stories").is_empty(),
        "expected no missing CORE Story warning once all CORE Stories exist: {doc3}"
    );

    // 4. Stage 0 `--contracts` mode suppresses missing CORE Stories before Wave 1 writes Stories.
    let dir3 = tempfile::tempdir().unwrap();
    let root3 = dir3.path();
    write(root3, "product/map.md", map);
    write(
        root3,
        "product/plan.md",
        "# Pocket: plan\n\n## Runs\n\n| Run | Part | Slice | Stories | Needs | Owns |\n|---|---|---|---|---|---|\n| R1 | phone | 1 | S1, S2 | — | prompts/phone/ |\n",
    );
    let (rc_contracts, doc_contracts) = lint_opts(root3, &[], true);
    assert_eq!(rc_contracts, 0, "{doc_contracts}");
    assert!(
        findings_with_code(&doc_contracts, "product-map-missing-core-stories").is_empty(),
        "--contracts mode must not warn about Wave 1 Stories not yet authored: {doc_contracts}"
    );
}

#[test]
fn mermaid_end_node_id_is_caught_without_false_positives_on_subgraph_or_labels() {
    // 1. Valid Mermaid diagrams: subgraph ... end, nested subgraphs, labels containing "end",
    // non-reserved identifiers (end_node, end-node, backend, End), comments, sequenceDiagram.
    let valid_md = r#"# Order flow

```mermaid
flowchart TD
  subgraph Checkout
    subgraph Validation
      start["Start flow"] --> check{"At the end?"}
      check -- until end --> end_node["Done"]
      check -->|end| backend["Backend"]
    end
  end
  %% This comment talks about end
  end_node --> End["Capitalized End is allowed"]
  End --> end-node["Hyphenated id"]
```

```mermaid
sequenceDiagram
  Alice->>Bob: Start
  alt finished
    Bob-->>Alice: Done
  end
```
"#;
    let valid_findings = collect_markdown_integrity_findings(valid_md, "prompts/orders.prompt.md");
    assert!(
        valid_findings.is_empty(),
        "valid Mermaid diagrams must produce zero findings, got: {valid_findings:?}"
    );

    // 2. Invalid Mermaid diagrams using bare lowercase `end` as a node ID (including inside a subgraph).
    let invalid_md = r#"# Broken flow

```mermaid
flowchart TD
  subgraph Main
    A["Start"] --> end[Finish]
    B --> end
    end --> C
    D -- Yes --> end
    style end fill:#f9f
  end
```
"#;
    let invalid_findings =
        collect_markdown_integrity_findings(invalid_md, "prompts/broken.prompt.md");
    let end_findings: Vec<_> = invalid_findings
        .iter()
        .filter(|f| f.code() == "mermaid-reserved-end-node")
        .collect();
    assert_eq!(
        end_findings.len(),
        5,
        "expected exactly 5 offending lines (and NOT the closing subgraph `end`): {invalid_findings:?}"
    );
    let lines: Vec<usize> = end_findings.iter().map(|f| f.line()).collect();
    assert_eq!(lines, vec![6, 7, 8, 9, 10], "{end_findings:?}");
    for finding in &end_findings {
        assert_eq!(finding.default_severity(), "error");
        let fix = finding.fix().unwrap_or("");
        assert!(
            fix.contains("end_node") && fix.contains("finish"),
            "fix should suggest renaming `end`: {fix}"
        );
    }

    // 3. End-to-end `pdd lint` catches bare `end` inside prompts and product/architecture.md.
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(root, "prompts/flow.prompt.md", invalid_md);
    write(
        root,
        "product/architecture.md",
        "# Architecture\n\n```mermaid\ngraph LR\n  init --> end\n```\n",
    );
    let (code, doc) = lint(root, &[]);
    assert_eq!(code, 1, "bare `end` node ID should fail lint: {doc}");
    let hits = findings_with_code(&doc, "mermaid-reserved-end-node");
    assert_eq!(hits.len(), 6, "5 in prompt + 1 in architecture.md: {doc}");
    assert!(hits.iter().any(|f| f["path"] == "product/architecture.md"));
}

#[test]
fn svg_lint_reports_all_errors_at_once() {
    // 1. Multi-error SVG (missing viewBox, disallowed element, 2 disallowed attrs, unresolved #href).
    let multi_err_svg = r##"<svg xmlns="http://www.w3.org/2000/svg">
  <foreignObject width="10" height="10"/>
  <rect x="0" y="0" width="10" height="10" aria-disabled="true" fill="var(--bg)"/>
  <use href="#missing-id"/>
</svg>
"##;
    let errs = validate_svg_xml_all(multi_err_svg).expect_err("expected multiple SVG errors");
    assert_eq!(
        errs.len(),
        5,
        "expected all 5 errors reported at once: {errs:?}"
    );
    let joined: String = errs
        .iter()
        .map(|(p, m, l)| format!("{l}:{p}:{m}"))
        .collect::<Vec<_>>()
        .join("\n");
    assert!(joined.contains("missing SVG viewBox"), "{joined}");
    assert!(joined.contains("element <foreignObject>"), "{joined}");
    assert!(
        joined.contains("attribute \"aria-disabled\" on <rect>"),
        "{joined}"
    );
    assert!(joined.contains("attribute \"fill\" on <rect>"), "{joined}");
    assert!(
        joined.contains("unresolved SVG reference \"#missing-id\""),
        "{joined}"
    );

    // 2. End-to-end `pdd lint` emits all 5 findings for the drawing in a single run.
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(root, "prompts/views/home.ui.svg", multi_err_svg);
    write(
        root,
        "prompts/home.prompt.md",
        "# Home\n\n## Appearance\n\nFidelity: Relational\n\n![Home](views/home.ui.svg)\n\n## Dependencies\n\nNone.\n",
    );
    let (code, doc) = lint(root, &[]);
    assert_eq!(code, 1, "{doc}");
    let svg_findings: Vec<_> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["path"] == "prompts/views/home.ui.svg")
        .collect();
    assert_eq!(
        svg_findings.len(),
        5,
        "expected all 5 SVG errors in one pdd lint run: {svg_findings:?}"
    );

    // 3. Multiple unsafe declarations (DOCTYPE + PI) are both collected.
    let multi_decl = "<!DOCTYPE svg>\n<?xml-stylesheet type=\"text/css\" href=\"x.css\"?>\n<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 10 10\"/>";
    let decl_errs = validate_svg_xml_all(multi_decl).expect_err("expected declaration errors");
    assert_eq!(decl_errs.len(), 2, "{decl_errs:?}");
    assert!(decl_errs.iter().any(|(_, m, _)| m.contains("DOCTYPE")));
    assert!(decl_errs
        .iter()
        .any(|(_, m, _)| m.contains("xml-stylesheet")));
}

#[test]
fn docs_prompting_md_story_and_scenario_examples_use_named_kebab_criteria() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let prompting = fs::read_to_string(repo_root.join("docs/PROMPTING.md")).unwrap();
    assert!(
        prompting.contains("1. **open-board**") && prompting.contains("2. **first-move**"),
        "docs/PROMPTING.md Tic-Tac-Toe Story must use named bold kebab-case criteria"
    );
    assert!(
        prompting.contains("1. **done-task**") && prompting.contains("3. **missing-task**"),
        "docs/PROMPTING.md CLI Story must use named bold kebab-case criteria"
    );
    assert!(
        prompting.contains(r#""open-board": ["#) && prompting.contains(r#""first-move": ["#),
        "docs/PROMPTING.md compact JSON scenario must key checks by named criteria"
    );
    assert!(
        !prompting.contains(r#""1": ["#) && !prompting.contains(r#""2": ["#),
        "docs/PROMPTING.md must not key scenario checks by legacy numbers"
    );

    // Verify the documented Story + scenario structure lints without legacy-criteria or unknown-criterion findings.
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "prompts/tictactoe.prompt.md",
        r#"# Tic-Tac-Toe

Play a 3x3 game of X and O.

## Controls

| Control | Tag#id | Takes | Returns | Calls |
|---|---|---|---|---|
| Board squares | `button#cell-0` .. `button#cell-8` | `click` | `state.board` | — |
| New Game | `button#new-game` | `click` | `state.board` | — |
"#,
    );
    write(
        root,
        "user_stories/play-tictactoe.md",
        r#"# Play a game of Tic-Tac-Toe

## Acceptance criteria

1. **open-board** Opening the game shows an empty 3x3 grid, status "Player X's turn", and a "New Game" button.
2. **first-move** Clicking the top-left square places "X" there and changes the status to "Player O's turn".
"#,
    );
    write(
        root,
        "tests/play-tictactoe.json",
        r#"{
  "entry_path": "prompts/tictactoe.prompt.md",
  "steps": [
    {
      "id": "open-board",
      "op": "render",
      "input": { "state": {} },
      "checks": {
        "open-board": [
          ["html_text", "p#status", "=", "Player X's turn"],
          ["html_exists", "button#new-game"]
        ]
      }
    },
    {
      "id": "x-plays-top-left",
      "op": "handle_event",
      "input": {
        "state": { "$step": "open-board#/state" },
        "event": { "kind": "button", "target": "cell-0", "value": "cell-0" }
      },
      "checks": {
        "first-move": [
          ["html_text", "button#cell-0", "=", "X"],
          ["html_text", "p#status", "=", "Player O's turn"]
        ]
      }
    }
  ]
}
"#,
    );
    let (code, doc) = lint(root, &[]);
    assert_eq!(
        code, 0,
        "documented named-criteria example must lint cleanly: {doc}"
    );
    assert!(
        doc["findings"].as_array().unwrap().is_empty(),
        "expected zero lint findings on documented example: {doc}"
    );
}
