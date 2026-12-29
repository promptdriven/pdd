use super::*;

const HOME: &str = "prompts/phone/home.prompt.md";
const TOUR: &str = "prompts/phone/tour.prompt.md";

fn screen(sandbox: &Sandbox, path: &str, body: &str) {
    sandbox.write(
        path,
        &format!("---\nkind: screen\n---\n# Screen\n\n{body}\n"),
    );
}

#[test]
fn two_way_screen_navigation_exempts_cycles_while_non_ui_cycles_still_warn() {
    let sandbox = Sandbox::new();
    sandbox.init("main");
    screen(&sandbox, HOME, "## Dependencies\n\n[Tour](tour.prompt.md)");
    screen(
        &sandbox,
        TOUR,
        "## Dependencies\n\n[Home](home.prompt.md)\n\n## Interface (Calls)\n\n| Operation | Calls |\n| --- | --- |\n| `render` | `missing_service.read` |",
    );
    sandbox.write(
        "user_stories/home.md",
        "# Open Home\n\nAs a shopper, I want to open Home, so that I see the menu.\n\n## Acceptance criteria\n\n1. **open-menu** Opening Home shows the menu.\n",
    );
    sandbox.write_json(
        "tests/home.json",
        &json!({
            "entry_path": HOME,
            "steps": [{
                "id": "open",
                "op": "render",
                "input": {"state": {"session_id": "example"}},
                "checks": {"open-menu": [["html_text", "h1#title", "=", "Menu"]]}
            }]
        }),
    );
    let check = sandbox.run(&["lint", "tests/home.json", "--fail-on-warning", "--json"]);
    assert_eq!(check.code, 0, "{check:?}");
    let doc = check.json();
    assert!(
        codes_at(&doc, "prompt-dependency-cycle").is_empty(),
        "{doc:#}"
    );
    assert!(codes_at(&doc, "unknown-target").is_empty(), "{doc:#}");
    assert!(
        doc["findings"].as_array().unwrap().is_empty(),
        "normal lint must not emit ui-missing-fresh-open or undeclared-html-selector: {doc:#}"
    );

    screen(
        &sandbox,
        TOUR,
        "## Dependencies\n\n[Home](home.prompt.md)\n[Router](router.prompt.md)",
    );
    let router = "prompts/phone/router.prompt.md";
    sandbox.write(
        router,
        "# Router\n\n## Dependencies\n\n[Home](home.prompt.md)\n",
    );
    let doc = sandbox.run(&["lint", "--json"]).json();
    assert_eq!(
        codes_at(&doc, "prompt-dependency-cycle").len(),
        1,
        "{doc:#}"
    );
    let cycle = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|finding| finding["code"] == "prompt-dependency-cycle")
        .unwrap();
    assert!(
        cycle["formatted"]
            .as_str()
            .unwrap()
            .contains("router.prompt.md"),
        "{cycle:#}"
    );
}

#[test]
fn lint_facts_only_accepts_arbitrary_screens_shared_seeds_and_removed_rule_configs() {
    let sandbox = Sandbox::new();
    sandbox.init("main");
    // 1. Arbitrary screen names with one-way links and no return link pass with 0 findings.
    screen(
        &sandbox,
        "prompts/app/dashboard.prompt.md",
        "Open [Report](report.prompt.md).",
    );
    screen(&sandbox, "prompts/app/report.prompt.md", "Shows a report.");

    // 2. Shared $seed with unused keys + count check on unchanged array (#4358 repro) passes.
    sandbox.write(
        "prompts/policy.prompt.md",
        "# Policy\n\nLists approval policies.\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `list_policies` | `{}` | `{ policies: object[] }` | `policy_store.read` |\n\n## External ports\n\n- `policy_store.read` returns `{ policies }`.\n",
    );
    sandbox.write_json(
        "contracts/seed-world.json",
        &json!({
            "approval_policies": [],
            "sessions": [{"id": "s1"}],
            "devices": [{"id": "d1"}]
        }),
    );
    sandbox.write(
        "user_stories/policy.md",
        "# Policy list\n\nAs a reviewer, I want policy lists checked.\n\n## Acceptance criteria\n\n1. **stays-empty** approval_policies stays empty.\n",
    );
    sandbox.write_json(
        "tests/policy.json",
        &json!({
            "entry_path": "prompts/policy.prompt.md",
            "initial_world": {"$seed": "contracts/seed-world.json"},
            "simulation": {
                "policy_store.read": {
                    "action": "world.read",
                    "world_pointer": "/approval_policies",
                    "result_template": {"policies": []},
                    "result_value_pointer": "/policies"
                }
            },
            "steps": [{
                "id": "s1",
                "op": "list_policies",
                "input": {},
                "checks": {
                    "stays-empty": [["world", "/approval_policies", "count", 0]]
                }
            }]
        }),
    );

    // 3. pdd.json configuring removed checks still parses cleanly with zero findings.
    sandbox.write_json(
        "pdd.json",
        &json!({
            "lint": {
                "disable": ["ui-unreachable-screen", "port-kind-collision"],
                "rules": {
                    "unbacked-world-seed": "off",
                    "unbacked-world-mutation": "warn",
                    "mocked-port-owner-mismatch": "error"
                }
            }
        }),
    );

    let check = sandbox.run(&["lint", "--fail-on-warning", "--json"]);
    assert_eq!(check.code, 0, "{check:?}");
    let doc = check.json();
    assert_eq!(doc["ok"], json!(true), "{doc:#}");
    assert_eq!(doc["findings"], json!([]), "{doc:#}");
    assert_eq!(doc["warnings"], json!([]), "{doc:#}");

    // 4. Fact checks (broken dependency link) still fail closed.
    sandbox.write(
        "prompts/broken.prompt.md",
        "# Broken\n\n## Dependencies\n\n- [Missing](../contracts/missing.md)\n",
    );
    let broken = sandbox.run(&["lint", "--json"]);
    assert_eq!(broken.code, 1, "{broken:?}");
    assert_eq!(
        codes_at(&broken.json(), "broken-dependency-link"),
        vec!["prompts/broken.prompt.md"]
    );
}
