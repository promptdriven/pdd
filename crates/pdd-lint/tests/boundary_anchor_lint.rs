//! #3897: offline contract section links (`contract-anchor-missing`, with `--diff` reverse
//! scope) and product boundary facts (`product-boundary-violation`,
//! `boundary-contract-one-sided`, `world-key-undeclared`).

use pdd_lint::runner::{run_local_lint_buffered, LocalLintRequest};
use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::Command;

fn git(root: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", "Test")
        .env("GIT_AUTHOR_EMAIL", "test@example.com")
        .env("GIT_COMMITTER_NAME", "Test")
        .env("GIT_COMMITTER_EMAIL", "test@example.com")
        .output()
        .expect("git");
    assert!(
        out.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn write(root: &Path, rel: &str, text: &str) {
    let path = root.join(rel);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn new_repo() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    git(dir.path(), &["init", "-q", "-b", "main"]);
    dir
}

fn lint(root: &Path, diff: Option<Option<&str>>) -> (i32, Value, String) {
    let mut out = String::new();
    let mut err = String::new();
    let rc = run_local_lint_buffered(
        &LocalLintRequest {
            cwd: root,
            words: &[],
            json: true,
            diff,
            base_ref: None,
            run_commands: false,
            trust_working_tree: false,
            include_svg: true,
            include_upstream: false,
        },
        &mut out,
        &mut err,
    );
    (rc, serde_json::from_str(&out).expect("json"), out)
}

fn found(doc: &Value, code: &str) -> Vec<(String, u64)> {
    let mut list: Vec<(String, u64)> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == code)
        .map(|f| {
            (
                f["path"].as_str().unwrap().to_string(),
                f["line"].as_u64().unwrap(),
            )
        })
        .collect();
    list.sort();
    list
}

// ---------- contract-anchor-missing ----------

const CONTRACT: &str = "# Orders\n\n## Records\n\n### Order\nWriter: server.\n\n| Field | Type | Req | Rules |\n|---|---|---|---|\n| id | text | yes | |\n\n### order_line\nOne line.\n\n## Messages\n\n#### Order view\nThe phone gets this back.\n\n```\n### Ghost\n```\n";

fn prompt(link: &str) -> String {
    format!("# Server\n\nKeep orders.\n\n## Dependencies\n\n- [Orders]({link})\n")
}

fn anchor_repo() -> tempfile::TempDir {
    let dir = new_repo();
    let root = dir.path();
    write(root, "contracts/orders.md", CONTRACT);
    for (name, link) in [
        ("h1", "../contracts/orders.md#orders"),
        ("h2", "../contracts/orders.md#records"),
        ("h3", "../contracts/orders.md#order"),
        ("h3-underscore", "../contracts/orders.md#order_line"),
        ("h4", "../contracts/orders.md#order-view"),
        ("whole", "../contracts/orders.md"),
    ] {
        write(root, &format!("prompts/{name}.prompt.md"), &prompt(link));
    }
    dir
}

#[test]
fn h1_to_h4_section_links_and_underscore_slugs_pass() {
    let dir = anchor_repo();
    let (rc, doc, _) = lint(dir.path(), None);
    assert_eq!(rc, 0, "{doc}");
    assert!(found(&doc, "contract-anchor-missing").is_empty(), "{doc}");
}

#[test]
fn missing_and_fenced_anchors_fail_at_the_link_line() {
    let dir = anchor_repo();
    let root = dir.path();
    write(
        root,
        "prompts/bad.prompt.md",
        "# Bad\n\nKeep orders.\n\n## Dependencies\n\n- [Orders](../contracts/orders.md#order)\n- [Typo](../contracts/orders.md#orderz) and [ghost](../contracts/orders.md#ghost)\n",
    );
    let (rc, doc, first) = lint(root, None);
    assert_eq!(rc, 1, "{doc}");
    assert_eq!(
        found(&doc, "contract-anchor-missing"),
        vec![
            ("prompts/bad.prompt.md".to_string(), 8),
            ("prompts/bad.prompt.md".to_string(), 8),
        ],
        "{doc}"
    );
    let problems = doc["problems"].to_string();
    assert!(
        problems.contains("contracts/orders.md#orderz"),
        "{problems}"
    );
    assert!(problems.contains("contracts/orders.md#ghost"), "{problems}");
    // Facts are deterministic: the same files give the same bytes.
    let (_, _, second) = lint(root, None);
    assert_eq!(first, second);
}

#[test]
fn diff_pulls_in_unchanged_prompts_that_link_a_renamed_or_removed_heading() {
    let dir = anchor_repo();
    let root = dir.path();
    git(root, &["add", "-A"]);
    git(root, &["commit", "-q", "-m", "base"]);

    // Rename `### Order` and remove `## Records`; the prompts stay unchanged.
    let changed = CONTRACT
        .replace("## Records\n", "## Saved\n")
        .replace("### Order\n", "### Purchase\n");
    write(root, "contracts/orders.md", &changed);
    let (rc, doc, _) = lint(root, Some(Some("main")));
    assert_eq!(rc, 1, "{doc}");
    assert_eq!(
        found(&doc, "contract-anchor-missing"),
        vec![
            ("prompts/h2.prompt.md".to_string(), 7),
            ("prompts/h3.prompt.md".to_string(), 7),
        ],
        "{doc}"
    );

    // A contract edit that keeps every linked heading reports nothing.
    write(
        root,
        "contracts/orders.md",
        &format!("{CONTRACT}\n## Notes\nMore text.\n"),
    );
    let (rc, doc, _) = lint(root, Some(Some("main")));
    assert_eq!(rc, 0, "{doc}");
    assert!(found(&doc, "contract-anchor-missing").is_empty(), "{doc}");
}

// ---------- product boundaries ----------

const MAP: &str = "# Shop: map\n\nSize: medium\n\n## Parts\n\n| Part | Folder | What it is |\n|---|---|---|\n| phone | prompts/phone | Orders. |\n| server | prompts/server | Keeps orders. |\n| barista | prompts/barista | Makes drinks. |\n";

fn plan(rows: &str, runs: &str) -> String {
    format!(
        "# Shop: plan\n\n## Boundaries\n| From | To | What crosses | Contract |\n|---|---|---|---|\n{rows}Never crosses: the phone never talks to the barista.\n\n## Runs\n{runs}"
    )
}

const ROWS: &str = "| phone | server | order_in | contracts/phone-server.md |\n| server | barista | ticket | contracts/server-barista.md |\n| server | browser | status page | contracts/status.md |\n";

fn deps(title: &str, links: &[&str]) -> String {
    let lines: Vec<String> = links.iter().map(|l| format!("- [Dep]({l})")).collect();
    format!(
        "# {title}\n\nDo the work.\n\n## Dependencies\n\n{}\n",
        lines.join("\n")
    )
}

fn product_repo() -> tempfile::TempDir {
    let dir = new_repo();
    let root = dir.path();
    write(root, "product/map.md", MAP);
    write(
        root,
        "product/plan.md",
        &plan(ROWS, "| Run | Part | Slice | Stories | Needs |\n|---|---|---|---|---|\n| s1 | server | 1 | S01 | plan PR |\n"),
    );
    for c in ["phone-server", "server-barista", "status", "world"] {
        write(
            root,
            &format!("contracts/{c}.md"),
            &format!("# {c}\n\n## Records\n\n### Order\nWriter: server.\n"),
        );
    }
    write(
        root,
        "prompts/phone/app.prompt.md",
        &deps(
            "App",
            &[
                "../../contracts/phone-server.md",
                "../../contracts/world.md",
                "../server/orders.prompt.md",
            ],
        ),
    );
    write(
        root,
        "prompts/server/orders.prompt.md",
        &deps(
            "Orders",
            &[
                "../../contracts/phone-server.md#order",
                "../../contracts/server-barista.md",
                "../../contracts/status.md",
            ],
        ),
    );
    write(
        root,
        "prompts/barista/board.prompt.md",
        &deps(
            "Board",
            &[
                "../../contracts/server-barista.md",
                "../../contracts/world.md",
            ],
        ),
    );
    dir
}

#[test]
fn a_clean_multi_part_product_has_no_boundary_findings() {
    let dir = product_repo();
    let (rc, doc, _) = lint(dir.path(), None);
    assert_eq!(rc, 0, "{doc}");
    for code in [
        "product-boundary-violation",
        "boundary-contract-one-sided",
        "world-key-undeclared",
    ] {
        assert!(found(&doc, code).is_empty(), "{code}: {doc}");
    }
}

#[test]
fn cross_part_links_need_a_boundary_row_or_a_shared_surface() {
    let dir = product_repo();
    let root = dir.path();
    // The phone links the barista board and the barista's contract: no row allows either.
    write(
        root,
        "prompts/phone/app.prompt.md",
        &deps(
            "App",
            &[
                "../../contracts/phone-server.md",
                "../../contracts/server-barista.md#order",
                "../barista/board.prompt.md",
            ],
        ),
    );
    // The barista links back to the server: the server -> barista row allows either direction.
    write(
        root,
        "prompts/barista/board.prompt.md",
        &deps(
            "Board",
            &[
                "../../contracts/server-barista.md",
                "../server/orders.prompt.md",
            ],
        ),
    );
    let (rc, doc, _) = lint(root, None);
    assert_eq!(rc, 0, "warnings only: {doc}");
    assert_eq!(
        found(&doc, "product-boundary-violation"),
        vec![
            ("prompts/phone/app.prompt.md".to_string(), 8),
            ("prompts/phone/app.prompt.md".to_string(), 9),
        ],
        "{doc}"
    );

    // A run that lists the barista as a shared surface of the phone allows the prompt link.
    write(
        root,
        "product/plan.md",
        &plan(ROWS, "| Run | Part | Slice | Stories | Needs | Shared surfaces |\n|---|---|---|---|---|---|\n| p1 | phone | 1 | P01 | plan PR | barista |\n"),
    );
    let (_, doc, _) = lint(root, None);
    let left = found(&doc, "product-boundary-violation");
    assert_eq!(
        left,
        vec![("prompts/phone/app.prompt.md".to_string(), 8)],
        "{doc}"
    );
    assert!(doc["warnings"].to_string().contains("server-barista.md"));
}

#[test]
fn wildcard_rows_and_outside_actors_are_handled() {
    let dir = product_repo();
    let root = dir.path();
    write(
        root,
        "prompts/phone/app.prompt.md",
        &deps("App", &["../barista/board.prompt.md"]),
    );
    // `all` covers every part; `browser` is an outside actor and adds nothing.
    write(
        root,
        "product/plan.md",
        &plan(
            "| all | barista | ticket | contracts/server-barista.md |\n| browser | server | page | contracts/status.md |\n",
            "",
        ),
    );
    let (_, doc, _) = lint(root, None);
    assert!(
        found(&doc, "product-boundary-violation").is_empty(),
        "{doc}"
    );
    assert!(
        found(&doc, "boundary-contract-one-sided").is_empty(),
        "{doc}"
    );
}

#[test]
fn a_contract_linked_by_only_one_side_of_its_row_is_reported() {
    let dir = product_repo();
    let root = dir.path();
    // The phone stops linking the phone/server contract and the server prompt.
    write(
        root,
        "prompts/phone/app.prompt.md",
        &deps("App", &["../../contracts/world.md"]),
    );
    let (rc, doc, _) = lint(root, None);
    assert_eq!(rc, 0, "{doc}");
    assert_eq!(
        found(&doc, "boundary-contract-one-sided"),
        vec![("product/plan.md".to_string(), 6)],
        "{doc}"
    );
    assert!(doc["warnings"].to_string().contains("no prompt in phone"));

    // Linking the server prompt that links the contract is enough for the phone side.
    write(
        root,
        "prompts/phone/app.prompt.md",
        &deps("App", &["../server/orders.prompt.md"]),
    );
    let (_, doc, _) = lint(root, None);
    assert!(
        found(&doc, "boundary-contract-one-sided").is_empty(),
        "{doc}"
    );
}

#[test]
fn single_app_repos_get_no_boundary_findings() {
    let dir = new_repo();
    let root = dir.path();
    write(
        root,
        "contracts/units.md",
        "# Units\n\n## Celsius\nDegrees.\n",
    );
    write(
        root,
        "prompts/a.prompt.md",
        &deps("A", &["../contracts/units.md#celsius", "b.prompt.md"]),
    );
    write(root, "prompts/b.prompt.md", "# B\n\nHelp.\n");
    let (rc, doc, _) = lint(root, None);
    assert_eq!(rc, 0, "{doc}");
    assert_eq!(doc["warnings"], serde_json::json!([]), "{doc}");
}

// ---------- world-key-undeclared ----------

const WORLD: &str = "# World\n\n| Key | What it holds | Writer | Readers | How it is written |\n|---|---|---|---|---|\n| orders | Orders | server | phone | Add. |\n| `tickets` | Tickets | barista | server | Add. |\n";

fn binding(action: &str, pointer: &str) -> String {
    format!(
        r#"{{"action": "{action}", "world_pointer": "{pointer}", "key_argument_pointer": "/key", "value_argument_pointer": "/value", "item_key_pointer": null, "item_value_pointer": null, "result_template": {{"value": []}}, "result_value_pointer": "/value"}}"#
    )
}

#[test]
fn simulation_writes_to_undeclared_unseeded_world_keys_are_reported() {
    let dir = product_repo();
    let root = dir.path();
    write(root, "contracts/world.md", WORLD);
    write(
        root,
        "contracts/seed-world.json",
        r#"{"orders": [], "tickets": [], "menu": []}"#,
    );
    write(
        root,
        "user_stories/s01.md",
        "# S01\n\n1. The server keeps an order.\n",
    );
    let scenario = format!(
        r#"{{
  "entry_path": "prompts/server/orders.prompt.md",
  "initial_world": {{"$seed": "contracts/seed-world.json", "local_cache": {{}}, "set": {{"/drafts": []}}}},
  "simulation": {{
    "orders.save": {},
    "tickets.save": {},
    "menu.save": {},
    "cache.save": {},
    "drafts.save": {},
    "order.save": {},
    "audit.write": {},
    "whole.save": {}
  }},
  "steps": [{{"id": "a", "op": "main", "input": {{}}, "checks": {{"1": [["calls", "orders.save", "=", 0]]}}}}]
}}
"#,
        binding("key-value.put", "/orders"),
        binding("collection.merge", "/tickets/open"),
        binding("key-value.put", "/menu"),
        binding("key-value.put", "/local_cache"),
        binding("blob.write", "/drafts"),
        binding("key-value.put", "/order"),
        binding("port.write", "/audit"),
        binding("key-value.put", ""),
    );
    write(root, "tests/s01.json", &scenario);
    let (_, doc, _) = lint(root, None);
    // Only the typo `/order` is neither declared in world.md nor started by the scenario.
    assert_eq!(
        found(&doc, "world-key-undeclared"),
        vec![("tests/s01.json".to_string(), 10)],
        "{doc}"
    );
    assert!(
        doc["warnings"].to_string().contains("\\\"order\\\""),
        "{doc}"
    );
}

#[test]
fn simulation_shorthands_and_world_write_sql_execute_catch_undeclared_world_keys() {
    let dir = product_repo();
    let root = dir.path();
    write(root, "contracts/world.md", WORLD);
    write(
        root,
        "user_stories/s02.md",
        "# S02\n\n## Acceptance criteria\n\n1. Writes world data safely.\n",
    );
    let scenario = r#"{
  "entry_path": "prompts/server/orders.prompt.md",
  "initial_world": {
    "local_db": {"schema": ["CREATE TABLE t (id TEXT)"], "rows": {"t": []}}
  },
  "simulation": {
    "orders.write_ok": "world.write(/orders, value=/o)",
    "local_db.exec_ok": "sql.exec(/local_db)",
    "bad.world_short": "world.write(/phantom_world, value=/o)",
    "bad.sql_short": "sql.exec(/phantom_sql)",
    "bad.kv_short": "kv.put(/phantom_kv, key=/k, value=/v)",
    "bad.world_explicit": {
      "action": "world.write",
      "world_pointer": "/explicit_world",
      "value_argument_pointer": "/v",
      "result_template": {"ok": true},
      "result_value_pointer": null
    },
    "bad.sql_explicit": {
      "action": "sql.execute",
      "world_pointer": "/explicit_sql",
      "statement_argument_pointer": "/sql",
      "parameters_argument_pointer": null,
      "result_mode": "empty",
      "result_template": {"ok": true},
      "result_value_pointer": null
    }
  },
  "steps": [{"id": "a", "op": "main", "input": {}, "checks": {"1": [["calls", "orders.write_ok", "=", 0]]}}]
}
"#;
    write(root, "tests/s02.json", scenario);
    let (_, doc, _) = lint(root, None);
    let undeclared: Vec<String> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "world-key-undeclared")
        .map(|f| f["message"].as_str().unwrap().to_string())
        .collect();
    for expected_key in [
        "phantom_world",
        "phantom_sql",
        "phantom_kv",
        "explicit_world",
        "explicit_sql",
    ] {
        assert!(
            undeclared.iter().any(|m| m.contains(expected_key)),
            "expected world-key-undeclared for {expected_key} in {undeclared:?}"
        );
    }
    for ok_key in ["\"orders\"", "\"local_db\""] {
        assert!(
            !undeclared.iter().any(|m| m.contains(ok_key)),
            "unexpected world-key-undeclared for declared/seeded {ok_key} in {undeclared:?}"
        );
    }
}

#[test]
fn diff_editing_product_plan_keeps_untouched_legacy_prompts_out_of_scope() {
    let dir = product_repo();
    let root = dir.path();
    // Pre-existing legacy violation in untouched phone prompt (links barista directly).
    write(
        root,
        "prompts/phone/app.prompt.md",
        &deps(
            "App",
            &[
                "../../contracts/phone-server.md",
                "../barista/board.prompt.md",
            ],
        ),
    );
    git(root, &["add", "-A"]);
    git(root, &["commit", "-q", "-m", "base"]);

    // 1. Edit ONLY product/plan.md (adding a missing prompt under ## Prompts).
    let updated_plan = format!(
        "{}\n## Prompts\n\n- `prompts/phone/app.prompt.md`\n- `prompts/server/orders.prompt.md`\n- `prompts/barista/board.prompt.md`\n- `prompts/server/missing-new.prompt.md`\n",
        plan(
            ROWS,
            "| Run | Part | Slice | Stories | Needs |\n|---|---|---|---|---|\n| s1 | server | 1 | S01 | plan PR |\n| s2 | barista | 1 | S02 | s1 |\n",
        )
    );
    write(root, "product/plan.md", &updated_plan);

    let (rc, doc, _) = lint(root, Some(Some("main")));
    assert_eq!(rc, 0, "warnings only: {doc}");
    assert!(
        found(&doc, "product-boundary-violation").is_empty(),
        "editing product/plan.md under --diff must not flag untouched legacy prompts: {doc}"
    );
    assert_eq!(
        found(&doc, "product-prompt-inventory-drift")
            .iter()
            .map(|(p, _)| p.as_str())
            .collect::<Vec<_>>(),
        vec!["product/plan.md"],
        "plan-level inventory drift on edited product/plan.md should still report: {doc}"
    );

    // 2. Also touch barista prompt with a cross-part violation; only the touched prompt reports.
    write(
        root,
        "prompts/barista/board.prompt.md",
        &deps(
            "Board",
            &[
                "../../contracts/server-barista.md",
                "../phone/app.prompt.md",
            ],
        ),
    );
    let (_, doc_touched, _) = lint(root, Some(Some("main")));
    let touched_paths: Vec<String> = found(&doc_touched, "product-boundary-violation")
        .into_iter()
        .map(|(p, _)| p)
        .collect();
    assert_eq!(
        touched_paths,
        vec!["prompts/barista/board.prompt.md".to_string()],
        "only touched prompt should report product-boundary-violation under --diff: {doc_touched}"
    );

    // 3. Full-repo lint still reports both prompts.
    let (_, doc_full, _) = lint(root, None);
    let full_paths: Vec<String> = found(&doc_full, "product-boundary-violation")
        .into_iter()
        .map(|(p, _)| p)
        .collect();
    assert_eq!(
        full_paths,
        vec![
            "prompts/barista/board.prompt.md".to_string(),
            "prompts/phone/app.prompt.md".to_string(),
        ],
        "full-repo lint should report both violations: {doc_full}"
    );
}
