use crate::helpers::*;
use serde_json::{json, Value};
use tempfile::tempdir;

#[test]
fn issue_4358_shared_seed_and_unchanged_count_pass_cleanly_in_short_and_v1() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    let prompt = "# Policy\n\nOwns policy evaluation.\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `list_policies` | `{}` | `{ policies: object[] }` | `policy_store.read` |\n";
    let story = "# Policy list\n\n## Acceptance criteria\n\n1. **empty-policies** Approval policies stay empty.\n";
    let seed = json!({
        "approval_policies": [],
        "sessions": [{"id": "s1"}],
        "devices": [{"id": "d1"}]
    });

    write(root, "prompts/policy.prompt.md", prompt);
    write(root, "user_stories/policy.md", story);
    write(root, "contracts/seed-world.json", &seed.to_string());

    // Short JSON form (exact #4358 reproduction)
    let short = json!({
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
            "id": "check-empty",
            "op": "list_policies",
            "input": {},
            "checks": {
                "empty-policies": [["world", "/approval_policies", "count", 0]]
            }
        }]
    });
    write(root, "tests/policy.json", &short.to_string());

    let (status, doc) = lint(root);
    assert_eq!(status, 0, "short JSON #4358 repro must exit 0: {doc:#}");
    assert!(
        doc["findings"].as_array().unwrap().is_empty(),
        "short JSON #4358 repro must emit 0 findings: {doc:#}"
    );

    // Even when `unbacked-world-seed` is explicitly enabled via pdd.json, inherited `$seed`
    // keys (`sessions`, `devices`) must NEVER fire!
    write(
        root,
        "pdd.json",
        r#"{"lint":{"rules":{"unbacked-world-seed":"warn"}}}"#,
    );
    let (status_optin, doc_optin) = lint(root);
    assert_eq!(status_optin, 0, "{doc_optin:#}");
    assert!(
        doc_optin["findings"].as_array().unwrap().is_empty(),
        "inherited $seed keys must not fire even when unbacked-world-seed is opted in: {doc_optin:#}"
    );

    // Canonical v1 form with `step_id`
    write(
        root,
        "user_stories/policy.md",
        "# Policy list\n\n## Acceptance criteria\n\n1. Approval policies stay empty.\n",
    );
    let cid = criterion_content_id("Approval policies stay empty.", "user_stories/policy.md");
    let v1 = json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "story_path": "user_stories/policy.md",
        "initial_world": {"$seed": "contracts/seed-world.json"},
        "criteria": [{"id": cid, "text": "Approval policies stay empty."}],
        "simulation": {
            "policy_store.read": {
                "action": "world.read",
                "world_pointer": "/approval_policies",
                "key_argument_pointer": null,
                "value_argument_pointer": null,
                "item_key_pointer": null,
                "item_value_pointer": null,
                "result_template": {"policies": []},
                "result_value_pointer": "/policies"
            }
        },
        "steps": [{
            "step_id": "check-empty-v1",
            "entry_path": "prompts/policy.prompt.md",
            "operation": "list_policies",
            "input": {},
            "checks": [{
                "criterion_id": cid,
                "target": "world",
                "path": "/approval_policies",
                "op": "count",
                "value": 0
            }]
        }]
    });
    write(root, "tests/policy.json", &v1.to_string());
    let (status_v1, doc_v1) = lint(root);
    assert_eq!(
        status_v1, 0,
        "canonical v1 #4358 repro must exit 0: {doc_v1:#}"
    );
    let v1_non_legacy: Vec<&Value> = doc_v1["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] != "legacy-criteria")
        .collect();
    assert!(
        v1_non_legacy.is_empty(),
        "canonical v1 #4358 repro must emit 0 non-legacy findings: {v1_non_legacy:#?}"
    );
}

#[test]
fn missing_seed_emits_only_structural_error_without_cascading_parity_noise() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    write(
        root,
        "pdd.json",
        r#"{"lint":{"rules":{"unbacked-world-seed":"warn"}}}"#,
    );
    write(root, PROMPT_PATH, PROMPT);
    write(
        root,
        STORY_PATH,
        "# Board\n\n## Acceptance criteria\n\n1. **ready** Ready.\n",
    );
    write(
        root,
        TEST_PATH,
        &json!({
            "entry_path": PROMPT_PATH,
            "initial_world": {
                "$seed": "contracts/missing-seed.json",
                "set": {"/accounts/0/status": "disabled"}
            },
            "simulation": {"clock.now": "clock.now"},
            "steps": [{
                "id": "s1",
                "op": "render",
                "input": {},
                "checks": {
                    "ready": [["world", "/accounts/0/status", "=", "disabled"]]
                }
            }]
        })
        .to_string(),
    );

    let (status, doc) = lint(root);
    assert_eq!(status, 1, "{doc:#}");
    let codes: Vec<&str> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|f| f["code"].as_str())
        .collect();
    assert!(codes.contains(&"seed-file-missing"), "{codes:?}");
    assert!(
        !codes.contains(&"unbacked-world-seed"),
        "missing $seed must NOT cascade fake unbacked-world-seed on `set`: {codes:?}"
    );
    assert!(
        !codes.contains(&"unbacked-world-mutation"),
        "missing $seed must NOT cascade fake unbacked-world-mutation: {codes:?}"
    );
}

#[test]
fn world_mutation_handles_exists_false_pointer_overlap_monotonic_steps_and_real_step_id() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let prompt = "# Orders\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `place` | `{}` | `{ ok: bool }` | `store.save` |\n";
    write(root, "prompts/orders.prompt.md", prompt);
    write(
        root,
        "user_stories/orders.md",
        "# Orders\n\n## Acceptance criteria\n\n1. **check-world** Checks world transitions.\n",
    );

    // 1. `exists: false` on missing path + descendant write `/account/balance` covering `/account` and `""` -> 0 findings!
    write(
        root,
        "tests/orders.json",
        &json!({
            "entry_path": "prompts/orders.prompt.md",
            "initial_world": {"account": {"balance": 10}, "orders": {}},
            "simulation": {
                "store.save": "world.write(/account/balance, value=/value)"
            },
            "steps": [{
                "id": "update-balance",
                "op": "place",
                "input": {},
                "checks": {
                    "check-world": [
                        ["world", "/orders/ord-9", "exists", false],
                        ["world", "/account", "=", {"balance": 20}],
                        ["world", "", "=", {"account": {"balance": 20}, "orders": {}}]
                    ]
                }
            }]
        })
        .to_string(),
    );
    let (s1, d1) = lint(root);
    assert_eq!(s1, 0, "{d1:#}");
    assert!(d1["findings"].as_array().unwrap().is_empty(), "{d1:#}");

    // 2. Future step override does NOT cover step 1's mutation check, AND diagnostic reports real `step_id`!
    write(
        root,
        "tests/orders.json",
        &json!({
            "entry_path": "prompts/orders.prompt.md",
            "initial_world": {"events": [], "null_key": null},
            "simulation": {
                "store.save": "world.read(/events)"
            },
            "steps": [
                {
                    "id": "step-early-check",
                    "op": "place",
                    "input": {},
                    "checks": {
                        "check-world": [
                            ["world", "/events", "count", 1],
                            ["world", "/null_key", "exists", false]
                        ]
                    }
                },
                {
                    "id": "step-late-writer",
                    "op": "place",
                    "input": {},
                    "simulation_overrides": [{
                        "operation": "store.save",
                        "criterion_id": "check-world",
                        "failure_quote": "late",
                        "reason": "late write",
                        "binding": {
                            "action": "port.write",
                            "world_pointer": "/events",
                            "result_template": {"ok": true}
                        }
                    }],
                    "checks": {
                        "check-world": [["world", "/events", "count", 1]]
                    }
                }
            ]
        })
        .to_string(),
    );
    let (s2, d2) = lint(root);
    assert_eq!(s2, 0, "preview warning must not fail lint: {d2:#}");
    let muts: Vec<&Value> = d2["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "unbacked-world-mutation")
        .collect();
    assert_eq!(
        muts.len(),
        2,
        "both /events and present null_key must warn on step-early-check: {d2:#}"
    );
    for m in &muts {
        assert_eq!(m["severity"], "warn");
        let msg = m["message"].as_str().unwrap();
        assert!(
            msg.contains("steps.step-early-check"),
            "must report real step_id: {msg}"
        );
    }
}

#[test]
fn guard1_reachability_guard3_html_ranges_and_guard4_composed_replies_work_end_to_end() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    // Thin wrapper prompt `prompts/mail.prompt.md#send` calling external `mail.send`:
    // Neither Guard 4a (`mocked-port-owner-shadow`) nor Guard 1a (`self-bound-port-prompt`) may fire!
    write(
        root,
        "prompts/mail.prompt.md",
        "# Mail\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `send` | `{ to: text }` | `{ sent: bool }` | `mail.send` |\n\n## External ports\n\n- `mail.send`\n",
    );
    write(
        root,
        "user_stories/mail.md",
        "# Mail\n\n## Acceptance criteria\n\n1. **send-ok** Sends mail.\n",
    );
    write(
        root,
        "tests/mail.json",
        &json!({
            "entry_path": "prompts/mail.prompt.md",
            "simulation": {
                "mail.send": {
                    "action": "fixture.lookup",
                    "result_template": {"sent": false},
                    "result_value_pointer": "/sent",
                    "cases": [{"args": {"to": "a@b.com"}, "result": true}]
                }
            },
            "steps": [{
                "id": "send-mail",
                "op": "send",
                "input": {"to": "a@b.com"},
                "checks": {"send-ok": [["result", "/sent", "=", true]]}
            }]
        })
        .to_string(),
    );
    let (sm, dm) = lint(root);
    assert_eq!(sm, 0, "{dm:#}");
    assert!(
        dm["findings"].as_array().unwrap().is_empty(),
        "thin wrapper + composed result_value_pointer must have 0 findings: {dm:#}"
    );

    // Screen prompt with numeric range `button#cell-0` .. `button#cell-8`, `iframe#preview`,
    // and CSS class selector `button#save.primary` + negative absence check `html_count = 0`:
    write(
        root,
        "prompts/board.prompt.md",
        "# Board\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `render` | `{}` | `{ html: text }` |\n| `handle_event` | `{ event: object }` | `{ html: text }` |\n\n## Controls\n\n| Control | Element |\n|---|---|\n| Cells | `button#cell-0` .. `button#cell-8` |\n| Save | `button#save` |\n| Frame | `iframe#preview` |\n",
    );
    write(
        root,
        "user_stories/board.md",
        "# Board\n\n## Acceptance criteria\n\n1. **play** Plays cell 4.\n",
    );
    write(
        root,
        "tests/board.json",
        &json!({
            "entry_path": "prompts/board.prompt.md",
            "steps": [
                {
                    "id": "open",
                    "op": "render",
                    "input": {},
                    "checks": {
                        "play": [
                            ["html_exists", "iframe#preview", true],
                            ["html_count", "button#save.primary", "=", 1],
                            ["html_exists", "button#admin-only", false],
                            ["html_count", "button#removed", "=", 0]
                        ]
                    }
                },
                {
                    "id": "click-4",
                    "op": "handle_event",
                    "input": {"event": {"kind": "button", "target": "cell-4"}},
                    "checks": {
                        "play": [["html_exists", "button#cell-4", true]]
                    }
                }
            ]
        })
        .to_string(),
    );
    let (sb, db) = lint(root);
    assert_eq!(sb, 0, "{db:#}");
    let ui_findings: Vec<&Value> = db["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| {
            matches!(
                f["code"].as_str(),
                Some("undeclared-html-selector" | "undeclared-screen-action")
            )
        })
        .collect();
    assert!(
        ui_findings.is_empty(),
        "range/iframe/class/negative-html must produce 0 UI findings: {ui_findings:#?}"
    );
}

#[test]
fn guard1_self_bound_and_cycles_fire_via_direct_local_peer_and_downstream_self_loop() {
    // 1. Direct & transitive (local op + peer prompt) `self-bound-port-prompt` MUST fire,
    // while unrelated unit step NOT reaching the port MUST stay silent.
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "prompts/orch.prompt.md",
        "# Orch\n\nLinks: [Helper](helper.prompt.md)\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `start` | `{}` | `{ ok: bool }` | `dispatch` |\n| `dispatch` | `{}` | `{ ok: bool }` | `helper.relay` |\n| `health` | `{}` | `{ ok: bool }` | — |\n",
    );
    write(
        root,
        "prompts/helper.prompt.md",
        "# Helper\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `relay` | `{}` | `{ ok: bool }` | `orch.start` |\n",
    );
    write(
        root,
        "user_stories/orch.md",
        "# Orch\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
    );
    write(
        root,
        "tests/orch.json",
        &json!({
            "entry_path": "prompts/orch.prompt.md",
            "simulation": {
                "orch.start": "port.prompt(prompts/orch.prompt.md#start)"
            },
            "steps": [
                {"id": "hit-self", "op": "start", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}},
                {"id": "safe-unit", "op": "health", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}
            ]
        })
        .to_string(),
    );
    let (status, doc) = lint(root);
    assert_eq!(status, 0, "preview guard must not fail lint: {doc:#}");
    let sb: Vec<&Value> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "self-bound-port-prompt")
        .collect();
    assert_eq!(
        sb.len(),
        1,
        "expected exactly 1 self-bound-port-prompt via local+peer reachability: {doc:#}"
    );
    assert!(sb[0]["message"]
        .as_str()
        .unwrap()
        .contains("steps.hit-self"));

    // 2. Downstream self-loop (`checkout#submit -> mailer#send -> mailer#send`) MUST fire
    // `port-prompt-recursion-cycle`, and step override breaking the cycle MUST silence it.
    let dir2 = tempfile::tempdir().unwrap();
    let root2 = dir2.path();
    write(
        root2,
        "prompts/checkout.prompt.md",
        "# Checkout\n\nLinks: [Mailer](mailer.prompt.md)\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `submit` | `{}` | `{ ok: bool }` | `mailer.send` |\n",
    );
    write(
        root2,
        "prompts/mailer.prompt.md",
        "# Mailer\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `send` | `{}` | `{ ok: bool }` | `mailer.send` |\n",
    );
    write(
        root2,
        "user_stories/checkout.md",
        "# Checkout\n\n## Acceptance criteria\n\n1. **ok** Submits.\n",
    );
    write(
        root2,
        "tests/checkout.json",
        &json!({
            "entry_path": "prompts/checkout.prompt.md",
            "simulation": {
                "mailer.send": "port.prompt(prompts/mailer.prompt.md#send)"
            },
            "steps": [{"id": "s1", "op": "submit", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}]
        })
        .to_string(),
    );
    let (s2, d2) = lint(root2);
    assert_eq!(s2, 0, "{d2:#}");
    let cyc: Vec<&Value> = d2["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "port-prompt-recursion-cycle")
        .collect();
    assert_eq!(
        cyc.len(),
        1,
        "downstream self-loop must fire port-prompt-recursion-cycle: {d2:#}"
    );
    assert!(cyc[0]["message"]
        .as_str()
        .unwrap()
        .contains("prompts/mailer.prompt.md#send -> prompts/mailer.prompt.md#send"));
}

#[test]
fn guard2_arrays_nested_missing_seed_optin_unused_seed_and_temporal_step_isolation() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "pdd.json",
        r#"{"lint":{"rules":{"unbacked-world-seed":"warn"}}}"#,
    );
    write(
        root,
        "prompts/svc.prompt.md",
        "# Svc\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ ok: bool }` |\n",
    );
    write(
        root,
        "user_stories/svc.md",
        "# Svc\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
    );
    // 1. Array `contains`/`not_contains` must fail open (0 `unbacked-world-mutation`), while
    // genuinely unused inline `orphan` triggers opt-in `unbacked-world-seed`.
    write(
        root,
        "tests/svc.json",
        &json!({
            "entry_path": "prompts/svc.prompt.md",
            "initial_world": {"tags": ["vip"], "events": [], "orphan": {"k": 1}},
            "simulation": {"clock.now": "clock.now"},
            "steps": [{
                "id": "s1",
                "op": "run",
                "input": {},
                "checks": {
                    "ok": [
                        ["world", "/tags", "contains", "vip"],
                        ["world", "/events", "not_contains", "SECRET"]
                    ]
                }
            }]
        })
        .to_string(),
    );
    let (s1, d1) = lint(root);
    assert_eq!(s1, 0, "{d1:#}");
    let codes1: Vec<&str> = d1["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|f| f["code"].as_str())
        .collect();
    assert!(
        !codes1.contains(&"unbacked-world-mutation"),
        "array contains/not_contains must not trigger false unbacked-world-mutation: {d1:#}"
    );
    assert!(
        codes1.contains(&"unbacked-world-seed"),
        "opt-in unbacked-world-seed must fire for unused inline key: {d1:#}"
    );

    // 2. Nested unresolved `$seed` must NOT cascade `unbacked-world-mutation`!
    write(
        root,
        "tests/svc.json",
        &json!({
            "entry_path": "prompts/svc.prompt.md",
            "initial_world": {"accounts": {"$seed": "contracts/missing.json"}},
            "simulation": {"clock.now": "clock.now"},
            "steps": [{
                "id": "s1",
                "op": "run",
                "input": {},
                "checks": {"ok": [["world", "/accounts/0/balance", "=", 99]]}
            }]
        })
        .to_string(),
    );
    let (_s2, d2) = lint(root);
    let codes2: Vec<&str> = d2["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|f| f["code"].as_str())
        .collect();
    assert!(codes2.contains(&"seed-file-missing"), "{codes2:?}");
    assert!(
        !codes2.contains(&"unbacked-world-mutation"),
        "nested missing $seed must NOT cascade fake unbacked-world-mutation: {d2:#}"
    );

    // 3. Omitted simulation on step 1 with override ONLY on step 2 must NOT cause a false
    // warning on step 1 (temporal per-step model).
    write(
        root,
        "tests/svc.json",
        &json!({
            "entry_path": "prompts/svc.prompt.md",
            "initial_world": {"balance": 100},
            "steps": [
                {
                    "id": "s1",
                    "op": "run",
                    "input": {},
                    "checks": {"ok": [["world", "/balance", "=", 75]]}
                },
                {
                    "id": "s2",
                    "op": "run",
                    "input": {},
                    "simulation_overrides": [{
                        "operation": "clock.now",
                        "criterion_id": "ok",
                        "failure_quote": "q",
                        "reason": "r",
                        "binding": {"action": "clock.now"}
                    }],
                    "checks": {"ok": [["result", "/ok", "=", true]]}
                }
            ]
        })
        .to_string(),
    );
    let (s3, d3) = lint(root);
    assert_eq!(s3, 0, "{d3:#}");
    assert!(
        !d3["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "unbacked-world-mutation"),
        "later-step override must not retroactively break step 1 default-state fail-open: {d3:#}"
    );
}

#[test]
fn guard3_positive_and_negative_ranges_templates_links_and_error_absence() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "docs/extra-controls.md",
        "# Extra UI Controls\n\n- `button#linked-ok`\n",
    );
    write(
        root,
        "prompts/screen.prompt.md",
        "# Screen\n\nSee [Policy](../policy.md#admin).\n\n## Dependencies\n\n- [Extra](../docs/extra-controls.md)\n\n<div data-id=\"secret\"></div>\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `render` | `{}` | `{ html: text }` |\n| `handle_event` | `{ event: object }` | `{ html: text }` |\n\n## Controls\n\n| Control | Element |\n|---|---|\n| Slots | `button#slot-01` through `button#slot-08` |\n| Grid | `div#cell-1-1` through `div#cell-4-4` |\n| Single hyphen | `button#step-1-3` |\n| Autopilot | `button#toggle-autopilot-<id>` |\n",
    );
    write(
        root,
        "user_stories/screen.md",
        "# Screen\n\n## Acceptance criteria\n\n1. **ok** Renders.\n",
    );
    write(
        root,
        "tests/screen.json",
        &json!({
            "entry_path": "prompts/screen.prompt.md",
            "steps": [
                {
                    "id": "valid-controls",
                    "op": "render",
                    "input": {},
                    "checks": {
                        "ok": [
                            ["html_exists", "button#slot-04", true],
                            ["html_exists", "div#cell-2-3", true],
                            ["html_exists", "button[id=\"toggle-autopilot-comp-macbook:maya-dev/pocket\"]", true],
                            ["html_exists", "button#linked-ok", true],
                            ["html_exists", "button#ghost-absent", false]
                        ]
                    }
                },
                {
                    "id": "valid-slash-event",
                    "op": "handle_event",
                    "input": {"event": {"kind": "button", "target": "toggle-autopilot-comp-macbook:maya-dev/pocket"}},
                    "checks": {"ok": [["html_exists", "button#slot-01", true]]}
                },
                {
                    "id": "undeclared-controls",
                    "op": "handle_event",
                    "input": {"event": {"kind": "button", "target": "admin"}},
                    "checks": {
                        "ok": [
                            ["error", "", "exists", false],
                            ["html_exists", "button#step-2", true],
                            ["html_exists", "div#secret", true]
                        ]
                    }
                }
            ]
        })
        .to_string(),
    );
    let (status, doc) = lint(root);
    assert_eq!(status, 0, "preview UI findings must not fail lint: {doc:#}");
    let html_msgs: Vec<String> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "undeclared-html-selector")
        .map(|f| f["message"].as_str().unwrap().to_string())
        .collect();
    let act_msgs: Vec<String> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "undeclared-screen-action")
        .map(|f| f["message"].as_str().unwrap().to_string())
        .collect();
    assert_eq!(
        html_msgs.len(),
        2,
        "expected exactly #step-2 (non-range) and #secret (data-id ignored), got: {html_msgs:?}"
    );
    assert!(html_msgs.iter().any(|m| m.contains("#step-2")));
    assert!(html_msgs.iter().any(|m| m.contains("#secret")));
    assert_eq!(
        act_msgs.len(),
        1,
        "error exists=false must NOT disable action check and link anchor #admin must NOT declare control: {act_msgs:?}"
    );
    assert!(act_msgs[0].contains("admin"));
}

#[test]
fn guard4_shadow_exclusion_return_shape_thin_wrapper_per_step_scope_and_bom_suppress() {
    // 1. Thin wrapper with DIFFERENT external wire arg AND return keys -> 0 findings across 4a, 4b, 4c!
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "prompts/mail.prompt.md",
        "# Mail\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `send` | `{ recipient: text }` | `{ sent: bool }` | `mail.send` |\n\n## External ports\n\n- `mail.send`\n",
    );
    write(
        root,
        "user_stories/mail.md",
        "# Mail\n\n## Acceptance criteria\n\n1. **ok** Sends.\n",
    );
    write(
        root,
        "tests/mail.json",
        &json!({
            "entry_path": "prompts/mail.prompt.md",
            "simulation": {
                "mail.send": {
                    "action": "fixture.lookup",
                    "cases": [{"args": {"to": "alice@example.com"}, "result": {"message_id": "m1"}}]
                }
            },
            "steps": [{"id": "s1", "op": "send", "input": {"recipient": "alice@example.com"}, "checks": {"ok": [["result", "/sent", "=", true]]}}]
        })
        .to_string(),
    );
    let (s_wrap, d_wrap) = lint(root);
    assert_eq!(s_wrap, 0, "{d_wrap:#}");
    assert!(
        d_wrap["findings"].as_array().unwrap().is_empty(),
        "thin wrapper with different external arg & return keys must have 0 findings: {d_wrap:#}"
    );

    // 2. Shadowed owner excludes BOTH Guard 4b AND Guard 4c consistently whether 4a is active,
    // disabled via `lint_suppress`, or disabled via `pdd.json`!
    let dir2 = tempfile::tempdir().unwrap();
    let root2 = dir2.path();
    write(
        root2,
        "prompts/billing/checkout.prompt.md",
        "# Checkout\n\n## Dependencies

- [Invoices](invoices.prompt.md)\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ ok: bool }` |\n",
    );
    write(
        root2,
        "prompts/billing/invoices.prompt.md",
        "# Invoices\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `closeInvoice` | `{ invoice_id: text }` | `id: text, reason?: text` |\n",
    );
    write(
        root2,
        "user_stories/checkout.md",
        "# Checkout\n\n## Acceptance criteria\n\n1. **ok** Closes.\n",
    );
    let shadow_doc = json!({
        "entry_path": "prompts/billing/checkout.prompt.md",
        "simulation": {
            "billing.closeInvoice": {
                "action": "fixture.lookup",
                "cases": [{"args": {"invoiceId": "bad"}, "result": true}]
            }
        },
        "steps": [{"id": "s1", "op": "run", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}]
    });
    write(root2, "tests/checkout.json", &shadow_doc.to_string());
    let (sa, da) = lint(root2);
    assert_eq!(sa, 0, "shadowed port must exclude Guard 4c error: {da:#}");
    let ca: Vec<&str> = da["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|f| f["code"].as_str())
        .collect();
    assert_eq!(ca, vec!["mocked-port-owner-shadow"], "{da:#}");

    // Disabling 4a via `lint_suppress` must produce the EXACT same exclusion of 4b & 4c!
    let mut sup_shadow = shadow_doc.clone();
    sup_shadow["lint_suppress"] = json!(["mocked-port-owner-shadow"]);
    write(root2, "tests/checkout.json", &sup_shadow.to_string());
    let (sb, db) = lint(root2);
    assert_eq!(sb, 0, "{db:#}");
    assert!(
        db["findings"].as_array().unwrap().is_empty(),
        "lint_suppress on 4a must preserve shadow exclusion for 4b & 4c: {db:#}"
    );

    // 3. Cross-part linked owner (NOT shadowed): non-object composed reply `true` fires Guard 4b
    // (`mocked-port-return-shape`) and bad Takes key fires Guard 4c (`mocked-port-owner-mismatch`)!
    // Also verify step 2's Markdown directive & port declaration CANNOT silence step 1's override,
    // and a 4-space nested list fenced directive CANNOT silence step 1!
    let dir3 = tempfile::tempdir().unwrap();
    let root3 = dir3.path();
    write(
        root3,
        "prompts/app/runner.prompt.md",
        "# Runner\n\n1. Example:\n\n    ```html\n    <!-- pdd-lint-disable all -->\n    ```\n\n## Dependencies

- [Invoices](../billing/invoices.prompt.md)\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ ok: bool }` |\n",
    );
    write(
        root3,
        "prompts/app/other.prompt.md",
        "<!-- pdd-lint-disable mocked-port-owner-mismatch -->\n# Other\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `noop` | `{}` | `{ ok: bool }` | `billing.closeInvoice` |\n",
    );
    write(
        root3,
        "prompts/billing/invoices.prompt.md",
        "# Invoices\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `closeInvoice` | `{ invoice_id: text }` | `id: text, reason?: text` |\n",
    );
    write(
        root3,
        "user_stories/runner.md",
        "# Runner\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
    );
    write(
        root3,
        "tests/runner.json",
        &json!({
            "steps": [
                {
                    "id": "s1",
                    "entry_path": "prompts/app/runner.prompt.md",
                    "op": "run",
                    "input": {},
                    "simulation_overrides": [{
                        "operation": "billing.closeInvoice",
                        "criterion_id": "ok",
                        "failure_quote": "q",
                        "reason": "r",
                        "binding": {
                            "action": "fixture.lookup",
                            "cases": [{"args": {"invoiceId": "bad"}, "result": true}]
                        }
                    }],
                    "checks": {"ok": [["result", "/ok", "=", true]]}
                },
                {
                    "id": "s2",
                    "entry_path": "prompts/app/other.prompt.md",
                    "op": "noop",
                    "input": {},
                    "checks": {"ok": [["result", "/ok", "=", true]]}
                }
            ]
        })
        .to_string(),
    );
    let (sc, dc) = lint(root3);
    assert_eq!(
        sc, 1,
        "step 1 bad Takes must exit 1 despite step 2 directive & list-fenced example: {dc:#}"
    );
    let cc: Vec<&str> = dc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|f| f["code"].as_str())
        .collect();
    assert!(
        cc.contains(&"mocked-port-return-shape"),
        "non-object reply `true` against `id: text, reason?: text` must fire Guard 4b: {dc:#}"
    );
    assert!(
        cc.contains(&"mocked-port-owner-mismatch"),
        "step 1 bad Takes must fire Guard 4c even when step 2 suppresses it: {dc:#}"
    );

    // Explicit split-rule override (`mocked-port-owner-mismatch: off`, `mocked-port-return-shape: error`)
    write(
        root3,
        "pdd.json",
        r#"{"lint":{"rules":{"mocked-port-owner-mismatch":"off","mocked-port-return-shape":"error"}}}"#,
    );
    let (sd, dd) = lint(root3);
    assert_eq!(
        sd, 1,
        "explicit split-rule error overrides umbrella off: {dd:#}"
    );
    let cd: Vec<(&str, &str)> = dd["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|f| Some((f["code"].as_str()?, f["severity"].as_str()?)))
        .collect();
    assert!(
        cd.contains(&("mocked-port-return-shape", "error")),
        "{dd:#}"
    );
    assert!(
        !cd.iter().any(|(c, _)| *c == "mocked-port-owner-mismatch"),
        "{dd:#}"
    );
}

#[test]
fn round3_regressions_overflow_umbrella_precedence_scc_bom_wrappers_and_controls() {
    // 1. Canonical v1 scenario with UTF-8 BOM MUST fail with `invalid-json` (matching hosted
    // JSON.parse) rather than passing lint unchecked!
    let dir_bom = tempfile::tempdir().unwrap();
    let rb = dir_bom.path();
    write(
        rb,
        "prompts/app.prompt.md",
        "# App\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ ok: bool }` |\n",
    );
    write(
        rb,
        "user_stories/app.md",
        "# App\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
    );
    let bom_v1 = format!(
        "\u{feff}{}",
        json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/app.md",
            "criteria": [{"id": "ok", "text": "Runs."}],
            "initial_world": {},
            "simulation": {},
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/app.prompt.md",
                "operation": "run",
                "input": {},
                "checks": [{"criterion_id": "ok", "target": "result", "path": "/ok", "op": "equals", "value": true}]
            }]
        })
    );
    write(rb, "tests/app.json", &bom_v1);
    let (s_bom, d_bom) = lint(rb);
    assert_eq!(
        s_bom, 1,
        "BOM scenario JSON must fail with invalid-json: {d_bom:#}"
    );
    assert!(
        d_bom["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "invalid-json"),
        "expected invalid-json on UTF-8 BOM scenario: {d_bom:#}"
    );

    // 2. 2D range overflow (`div#cell-0-1` .. `div#cell-18446744073709551615-1`), dotted HTML IDs
    // (`id="save.v2"`, bare column-0 `` `col0.id` `` in `## Controls`), `contracts/roles.md#admin`
    // in backticks NOT counting as a control, and `error /retryable = false` STILL counting as
    // error-expecting (not silencing error probe)!
    let dir_ui = tempfile::tempdir().unwrap();
    let rui = dir_ui.path();
    write(
        rui,
        "prompts/ui.prompt.md",
        "# UI\n\nRef `contracts/roles.md#admin`.\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `render` | `{}` | `{ html: text }` |\n| `handle_event` | `{ event: object }` | `{ html: text }` |\n\n## Controls\n\n| ID | Notes |\n|---|---|\n| `col0.id` | Bare col-0 dotted ID |\n| `div#cell-0-1` .. `div#cell-18446744073709551615-1` | Huge range must not panic |\n\n<button id=\"save.v2\">Save</button>\n",
    );
    write(
        rui,
        "user_stories/ui.md",
        "# UI\n\n## Acceptance criteria\n\n1. **ok** Renders.\n",
    );
    write(
        rui,
        "tests/ui.json",
        &json!({
            "entry_path": "prompts/ui.prompt.md",
            "steps": [
                {
                    "id": "valid-dotted",
                    "op": "render",
                    "input": {},
                    "checks": {
                        "ok": [
                            ["html_exists", "button[id=\"save.v2\"]", true],
                            ["html_exists", "button[id=\"col0.id\"]", true],
                            ["html_exists", "button#admin", true]
                        ]
                    }
                },
                {
                    "id": "error-retryable-probe",
                    "op": "handle_event",
                    "input": {"event": {"kind": "button", "target": "nonexistent"}},
                    "checks": {
                        "ok": [["error", "/retryable", "=", false]]
                    }
                }
            ]
        })
        .to_string(),
    );
    let (s_ui, d_ui) = lint(rui);
    assert_eq!(s_ui, 0, "{d_ui:#}");
    let html_codes: Vec<&str> = d_ui["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "undeclared-html-selector")
        .map(|f| f["message"].as_str().unwrap())
        .collect();
    assert_eq!(
        html_codes.len(),
        1,
        "save.v2 & col0.id must pass, while contracts/roles.md#admin must NOT declare #admin: {html_codes:?}"
    );
    assert!(html_codes[0].contains("#admin"));
    assert!(
        !d_ui["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "undeclared-screen-action"),
        "error /retryable = false expects an error object and must skip undeclared-screen-action: {d_ui:#}"
    );

    // 3. Local `lint_suppress: ["mocked-port-owner-mismatch"]` silences the blocking error
    // end-to-end, AND when `pdd.json` explicitly configures `mocked-port-return-shape: "error"`,
    // umbrella `lint_suppress` MUST NOT defeat the explicitly configured split rule!
    let dir_sup = tempfile::tempdir().unwrap();
    let rsup = dir_sup.path();
    write(
        rsup,
        "prompts/app/caller.prompt.md",
        "# Caller\n\n## Dependencies\n\n- [Invoices](../billing/invoices.prompt.md)\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ ok: bool }` |\n",
    );
    write(
        rsup,
        "prompts/billing/invoices.prompt.md",
        "# Invoices\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `closeInvoice` | `{ invoice_id: text }` | `{ id: text }` |\n",
    );
    write(
        rsup,
        "user_stories/caller.md",
        "# Caller\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
    );
    write(
        rsup,
        "tests/caller.json",
        &json!({
            "entry_path": "prompts/app/caller.prompt.md",
            "lint_suppress": ["mocked-port-owner-mismatch"],
            "simulation": {
                "billing.closeInvoice": {
                    "action": "fixture.lookup",
                    "cases": [{"args": {"invoiceId": "bad"}, "result": {"wrong": true}}]
                }
            },
            "steps": [{"id": "s1", "op": "run", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}]
        })
        .to_string(),
    );
    let (s_u1, d_u1) = lint(rsup);
    assert_eq!(
        s_u1, 0,
        "lint_suppress on mocked-port-owner-mismatch must silence blocking 4c: {d_u1:#}"
    );
    assert!(d_u1["findings"].as_array().unwrap().is_empty(), "{d_u1:#}");

    write(
        rsup,
        "pdd.json",
        r#"{"lint":{"rules":{"mocked-port-return-shape":"error"}}}"#,
    );
    let (s_u2, d_u2) = lint(rsup);
    assert_eq!(
        s_u2, 1,
        "explicit pdd.json split-rule error must NOT be defeated by local umbrella suppression: {d_u2:#}"
    );
    assert!(
        d_u2["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "mocked-port-return-shape" && f["severity"] == "error"),
        "{d_u2:#}"
    );

    // 4. Order-independent adapter cycle via Tarjan SCC: A calls B directly AND via adapter,
    //    and B calls A directly — MUST detect the adapter cycle regardless of call order!
    let dir_scc = tempfile::tempdir().unwrap();
    let rscc = dir_scc.path();
    write(
        rscc,
        "prompts/a.prompt.md",
        "# A\n\n## Dependencies\n\n- [B](b.prompt.md)\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `go` | `{}` | `{ ok: bool }` | `b.go`, `adapt.go` |\n",
    );
    write(
        rscc,
        "prompts/b.prompt.md",
        "# B\n\n## Dependencies\n\n- [A](a.prompt.md)\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `go` | `{}` | `{ ok: bool }` | `a.go` |\n",
    );
    write(
        rscc,
        "user_stories/a.md",
        "# A\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
    );
    write(
        rscc,
        "tests/a.json",
        &json!({
            "entry_path": "prompts/a.prompt.md",
            "simulation": {
                "adapt.go": "port.prompt(prompts/b.prompt.md#go)"
            },
            "steps": [{"id": "s1", "op": "go", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}]
        })
        .to_string(),
    );
    let (s_scc, d_scc) = lint(rscc);
    assert_eq!(s_scc, 0, "{d_scc:#}");
    assert!(
        d_scc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "port-prompt-recursion-cycle"),
        "SCC cycle detector must find mixed direct+adapter cycle regardless of call order: {d_scc:#}"
    );

    // 5. Linked wrapper (`prompts/mail.prompt.md#send` declaring `## External ports: mail.send`)
    //    reached from `checkout.prompt.md` must NOT produce false Guard 4a/4b/4c findings!
    let dir_lw = tempfile::tempdir().unwrap();
    let rlw = dir_lw.path();
    write(
        rlw,
        "prompts/checkout.prompt.md",
        "# Checkout\n\n## Dependencies\n\n- [Mail](mail.prompt.md)\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `submit` | `{}` | `{ ok: bool }` | `mail.send` |\n",
    );
    write(
        rlw,
        "prompts/mail.prompt.md",
        "# Mail\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `send` | `{ recipient: text }` | `{ sent: bool }` | `mail.send` |\n\n## External ports\n\n- `mail.send`\n",
    );
    write(
        rlw,
        "user_stories/checkout.md",
        "# Checkout\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
    );
    write(
        rlw,
        "tests/checkout.json",
        &json!({
            "entry_path": "prompts/checkout.prompt.md",
            "simulation": {
                "mail.send": {
                    "action": "fixture.lookup",
                    "cases": [{"args": {"to": "alice@example.com"}, "result": {"message_id": "m1"}}]
                }
            },
            "steps": [{"id": "s1", "op": "submit", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}]
        })
        .to_string(),
    );
    let (s_lw, d_lw) = lint(rlw);
    assert_eq!(s_lw, 0, "{d_lw:#}");
    assert!(
        d_lw["findings"].as_array().unwrap().is_empty(),
        "linked wrapper declaring external mail.send must have 0 Guard 4a/4b/4c findings: {d_lw:#}"
    );
}

#[test]
fn round4_svg_selector_error_exists_false_and_top_level_per_entry_suppression() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    // 1. `svg#chart` is a valid HTML/SVG selector, NOT a file extension!
    write(
        root,
        "prompts/chart.prompt.md",
        "# Chart\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `render` | `{}` | `{ html: text }` |\n\n## Controls\n\n| Control | Element |\n|---|---|\n| Chart canvas | `svg#chart` |\n",
    );
    write(
        root,
        "user_stories/chart.md",
        "# Chart\n\n## Acceptance criteria\n\n1. **show** Renders chart.\n",
    );
    write(
        root,
        "tests/chart.json",
        &json!({
            "entry_path": "prompts/chart.prompt.md",
            "steps": [{
                "id": "s1",
                "op": "render",
                "input": {},
                "checks": {"show": [["html_exists", "svg#chart", true]]}
            }]
        })
        .to_string(),
    );
    let (s1, d1) = lint(root);
    assert_eq!(s1, 0, "{d1:#}");
    assert!(
        d1["findings"].as_array().unwrap().is_empty(),
        "svg#chart declared in ## Controls must not emit undeclared-html-selector: {d1:#}"
    );

    // 2. `error /code exists false` asserts error absence (so Guard 3 checks undeclared-screen-action);
    //    `error /retryable = false` expects an error object (so Guard 3 skips undeclared-screen-action)!
    let dir2 = tempfile::tempdir().unwrap();
    let r2 = dir2.path();
    write(
        r2,
        "prompts/err.prompt.md",
        "# Err\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `handle_event` | `{ event: object }` | `{ html: text }` |\n\n## Controls\n\n| Control | Element |\n|---|---|\n| Save | `button#save` |\n",
    );
    write(
        r2,
        "user_stories/err.md",
        "# Err\n\n## Acceptance criteria\n\n1. **ok** Succeeds.\n2. **fail** Fails.\n",
    );
    write(
        r2,
        "tests/err.json",
        &json!({
            "entry_path": "prompts/err.prompt.md",
            "steps": [
                {
                    "id": "no-err",
                    "op": "handle_event",
                    "input": {"event": {"kind": "button", "target": "ghost-ok"}},
                    "checks": {
                        "ok": [
                            ["error", "/code", "exists", false],
                            ["result", "/html", "=", "<div></div>"]
                        ]
                    }
                },
                {
                    "id": "has-err",
                    "op": "handle_event",
                    "input": {"event": {"kind": "button", "target": "ghost-err"}},
                    "checks": {
                        "fail": [
                            ["error", "/retryable", "=", false]
                        ]
                    }
                }
            ]
        })
        .to_string(),
    );
    let (s2, d2) = lint(r2);
    assert_eq!(s2, 0, "{d2:#}");
    let action_msgs: Vec<&str> = d2["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "undeclared-screen-action")
        .filter_map(|f| f["message"].as_str())
        .collect();
    assert!(
        action_msgs.iter().any(|m| m.contains("ghost-ok")),
        "error /code exists false asserts no error and must run undeclared-screen-action: {d2:#}"
    );
    assert!(
        !action_msgs.iter().any(|m| m.contains("ghost-err")),
        "error /retryable = false expects an error and must skip undeclared-screen-action: {d2:#}"
    );

    // 3. Top-level simulation mock with mixed entries:
    //    - step A calls `mail.send` through a prompt with `<!-- pdd-lint-disable self-bound-port-prompt -->`
    //    - step B does NOT reach `mail.send` at all
    //    Unrelated step B must NOT block step A's per-prompt suppression!
    let dir3 = tempfile::tempdir().unwrap();
    let r3 = dir3.path();
    write(
        r3,
        "prompts/mail.prompt.md",
        "<!-- pdd-lint-disable self-bound-port-prompt -->\n# Mail\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `send` | `{}` | `{ ok: bool }` | `mail.send` |\n",
    );
    write(
        r3,
        "prompts/other.prompt.md",
        "# Other\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `ping` | `{}` | `{ ok: bool }` |\n",
    );
    write(
        r3,
        "user_stories/mail.md",
        "# Mail\n\n## Acceptance criteria\n\n1. **ok** Works.\n",
    );
    write(
        r3,
        "tests/mail.json",
        &json!({
            "simulation": {"mail.send": {
                "action": "port.prompt",
                "target": "prompts/mail.prompt.md",
                "operation": "send",
                "max_calls": 4,
                "request_template": {},
                "request_mapping": [],
                "response_template": {"ok": true},
                "response_mapping": []
            }},
            "steps": [
                {"id": "s1", "entry_path": "prompts/mail.prompt.md", "op": "send", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}},
                {"id": "s2", "entry_path": "prompts/other.prompt.md", "op": "ping", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}
            ]
        })
        .to_string(),
    );
    let (s3, d3) = lint(r3);
    assert_eq!(s3, 0, "{d3:#}");
    assert!(
        !d3["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "self-bound-port-prompt"),
        "unrelated step must not block per-prompt suppression of top-level self-bound-port-prompt: {d3:#}"
    );

    // 4. Nested missing `$seed` inside an external seed file emits `seed-file-missing`
    //    (and does NOT cascade into fake `unbacked-world-mutation`)!
    let dir4 = tempfile::tempdir().unwrap();
    let r4 = dir4.path();
    write(
        r4,
        "prompts/app.prompt.md",
        "# App\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ ok: bool }` |\n",
    );
    write(
        r4,
        "user_stories/app.md",
        "# App\n\n## Acceptance criteria\n\n1. **ok** Works.\n",
    );
    write(
        r4,
        "contracts/outer-seed.json",
        r#"{"nested": {"$seed": "missing-inner-seed.json"}}"#,
    );
    write(
        r4,
        "tests/app.json",
        &json!({
            "entry_path": "prompts/app.prompt.md",
            "initial_world": {"$seed": "contracts/outer-seed.json"},
            "simulation": {"clock.now": "clock.now"},
            "steps": [{
                "id": "s1",
                "op": "run",
                "input": {},
                "checks": {"ok": [["world", "/nested/v", "=", 1]]}
            }]
        })
        .to_string(),
    );
    let (s4, d4) = lint(r4);
    assert_eq!(s4, 1, "missing nested seed file must fail lint: {d4:#}");
    let nested_seed_msgs: Vec<&str> = d4["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "seed-file-missing")
        .filter_map(|f| f["message"].as_str())
        .collect();
    assert!(
        nested_seed_msgs
            .iter()
            .any(|m| m.contains("missing-inner-seed.json") && !m.contains("outer-seed.json")),
        "nested missing $seed must specifically report missing-inner-seed.json (not outer-seed.json): {nested_seed_msgs:?}"
    );
    assert!(
        !d4["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "unbacked-world-mutation"),
        "unavailable seed world must not cascade into unbacked-world-mutation: {d4:#}"
    );

    // 5. `scalar-input` refusal MUST remain an error (not silently downgraded to warn)!
    let dir5 = tempfile::tempdir().unwrap();
    let r5 = dir5.path();
    write(
        r5,
        "prompts/scalar.prompt.md",
        "# Scalar\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{ x: int }` | `{ ok: bool }` |\n",
    );
    write(
        r5,
        "user_stories/scalar.md",
        "# Scalar\n\n## Acceptance criteria\n\n1. **ok** Works.\n",
    );
    write(
        r5,
        "tests/scalar.json",
        &json!({
            "entry_path": "prompts/scalar.prompt.md",
            "steps": [
                {
                    "id": "s1",
                    "op": "run",
                    "input": {"x": 1},
                    "checks": {"ok": [["result", "/ok", "=", true]]}
                },
                {
                    "id": "s2",
                    "op": "run",
                    "input": {"$step": "s1:/ok"},
                    "checks": {"ok": [["result", "/ok", "=", true]]}
                }
            ]
        })
        .to_string(),
    );
    let (s5, d5) = lint(r5);
    assert_eq!(s5, 1, "scalar-input must fail lint as an error: {d5:#}");
    assert!(
        d5["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "scalar-input" && f["severity"] == "error"),
        "scalar-input must have severity=error: {d5:#}"
    );
}

#[test]
fn valid_initial_world_seed_with_missing_step_input_seed_emits_exactly_once() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    write(root, "pdd.json", r#"{"entry":"prompts/app.prompt.md"}"#);
    write(
        root,
        "user_stories/s1.md",
        "# S1\n\n## Acceptance Criteria\n\n1. Run op.\n",
    );
    write(
        root,
        "prompts/app.prompt.md",
        "# App\n\nOwns app.\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{ x: text }` | `{ ok: bool }` |\n",
    );
    write(root, "contracts/world.json", r#"{"items":[]}"#);
    write(
        root,
        "tests/s1.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/s1.md",
            "entry_path": "prompts/app.prompt.md",
            "criteria": [1],
            "initial_world": {"$seed": "contracts/world.json"},
            "steps": [
                {
                    "id": "s1",
                    "operation": "run",
                    "input": {"$seed": "contracts/missing-input.json"},
                    "checks": {"1": [["result", "/ok", "=", true]]}
                }
            ]
        }))
        .unwrap(),
    );
    let (code, doc) = lint(root);
    assert_eq!(code, 1, "{doc:#}");
    let seed_missing: Vec<&Value> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "seed-file-missing")
        .collect();
    assert_eq!(
        seed_missing.len(),
        1,
        "missing step input $seed must be reported exactly once when initial_world also uses $seed: {seed_missing:#?}"
    );
}

#[test]
fn round5_all_p0_p1_regressions_padding_panic_example_table_scoping_types_diff_and_single_seed() {
    use pdd_core::scenario::analyze_compiled_binding;
    use pdd_lint::runner::{run_local_lint_buffered, LocalLintRequest};

    // 1. Astra P0 #1: 65,536-digit leading-zero Controls range must NEVER panic!
    {
        let dir = tempdir().unwrap();
        let root = dir.path();
        let huge_zero = format!("{}0", "0".repeat(65_540));
        let huge_two = format!("{}2", "0".repeat(65_540));
        write(
            root,
            "prompts/screen.prompt.md",
            &format!(
                "# Screen\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `render` | `{{}}` | `{{ html: text }}` |\n| `handle_event` | `{{ event: object }}` | `{{ html: text }}` |\n\n## Controls\n\n- `button#cell-{huge_zero}` .. `button#cell-{huge_two}`\n- `<button id=\"save@home\">Save</button>`\n- `button#save.v2`\n"
            ),
        );
        write(
            root,
            "user_stories/screen.md",
            "# Screen\n\n## Acceptance criteria\n\n1. **ok** Controls work.\n",
        );
        write(
            root,
            "tests/screen.json",
            &json!({
                "entry_path": "prompts/screen.prompt.md",
                "steps": [
                    {
                        "id": "r1",
                        "op": "render",
                        "input": {},
                        "checks": {
                            "ok": [
                                ["html_exists", "button[id='save@home']", true],
                                ["html_text", "div#never-declared-err", "exists", false]
                            ]
                        }
                    },
                    {
                        "id": "e1",
                        "op": "handle_event",
                        "input": {"event": {"kind": "click", "target": "button#save.v2"}},
                        "checks": {"ok": [["html_exists", "button[id='save@home']", true]]}
                    }
                ]
            })
            .to_string(),
        );
        let (code, doc) = lint(root);
        assert_eq!(code, 0, "huge padding + id=save@home + html_text exists false + button#save.v2 must pass cleanly: {doc:#}");
        let ui_warns: Vec<&Value> = doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|f| {
                matches!(
                    f["code"].as_str(),
                    Some("undeclared-html-selector" | "undeclared-screen-action")
                )
            })
            .collect();
        assert!(
            ui_warns.is_empty(),
            "expected 0 UI false-positive warnings: {ui_warns:#?}"
        );
    }

    // 2. Astra P0 #2: `## Interfaces we do not implement` example table must NOT manufacture Guard 4c owner.
    {
        let dir = tempdir().unwrap();
        let root = dir.path();
        write(
            root,
            "prompts/mail.prompt.md",
            "# Mail\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `list` | `{}` | `{ items: text[] }` |\n\n## Interfaces we do not implement\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `send` | `{ recipient: text }` | `{ ok: bool }` |\n",
        );
        write(
            root,
            "prompts/checkout.prompt.md",
            "# Checkout\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `run` | `{}` | `{ ok: bool }` | `mail.send` |\n",
        );
        write(
            root,
            "user_stories/checkout.md",
            "# Checkout\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
        );
        write(
            root,
            "tests/checkout.json",
            &json!({
                "entry_path": "prompts/checkout.prompt.md",
                "simulation": {
                    "mail.send": {
                        "action": "fixture.lookup",
                        "cases": [{"args": {"to": "alice@example.com"}, "result": {"ok": true}}]
                    }
                },
                "steps": [{"id": "s1", "op": "run", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}]
            })
            .to_string(),
        );
        let (code, doc) = lint(root);
        assert_eq!(
            code, 0,
            "example table under non-interface heading must not trigger Guard 4c: {doc:#}"
        );
    }

    // 3. Astra P0 #3: unrelated operation (`idle`) in Entry B must NOT defeat Entry A's top-level suppression.
    {
        let dir = tempdir().unwrap();
        let root = dir.path();
        write(
            root,
            "prompts/billing/invoices.prompt.md",
            "# Invoices\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `closeInvoice` | `{ invoice_id: text, closed_at: ISO 8601 text, limit?: int >= 1, meta?: Map<text, text>, rows?: { id: text }[] }` | `{ ok: bool }` |\n",
        );
        write(
            root,
            "prompts/web/entry_a.prompt.md",
            "<!-- pdd-lint-disable mocked-port-owner-mismatch -->\n# Entry A\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `pay` | `{}` | `{ ok: bool }` | `billing.closeInvoice` |\n",
        );
        write(
            root,
            "prompts/web/entry_b.prompt.md",
            "# Entry B\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `idle` | `{}` | `{ ok: bool }` | — |\n| `issue` | `{}` | `{ ok: bool }` | `billing.closeInvoice` |\n",
        );
        write(
            root,
            "user_stories/journey.md",
            "# Journey\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
        );
        write(
            root,
            "tests/journey.json",
            &json!({
                "entry_path": "prompts/web/entry_a.prompt.md",
                "simulation": {
                    "billing.closeInvoice": {
                        "action": "fixture.lookup",
                        "cases": [{"args": {"invoiceId": "inv-1"}, "result": {"ok": true}}]
                    }
                },
                "steps": [
                    {"id": "s1", "entry_path": "prompts/web/entry_a.prompt.md", "op": "pay", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}},
                    {"id": "s2", "entry_path": "prompts/web/entry_b.prompt.md", "op": "idle", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}
                ]
            })
            .to_string(),
        );
        let (code, doc) = lint(root);
        assert_eq!(
            code, 0,
            "unrelated `idle` op in Entry B must not defeat Entry A suppression: {doc:#}"
        );
    }

    // 4. Opus P1-1 + Opus P1-2 + Astra P1 #12: unrelated same-part caller with `## External ports`
    //    must NOT turn off Guard 4c, and descriptive braced types (`ISO 8601 text`, `int >= 1`,
    //    `Map<text, text>`, `{ id: text }[]`) must STILL catch unknown arg keys!
    {
        let dir = tempdir().unwrap();
        let root = dir.path();
        write(
            root,
            "prompts/billing/invoices.prompt.md",
            "# Invoices\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `closeInvoice` | `{ invoice_id: text, closed_at: ISO 8601 text, limit?: int >= 1, labels?: Map<text, text>, rows?: { id: text }[] }` | `{ ok: bool }` |\n",
        );
        write(
            root,
            "prompts/billing/reminders.prompt.md",
            "# Reminders\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `remind` | `{}` | `{ ok: bool }` | `billing.closeInvoice` |\n\n## External ports\n\n- `billing.closeInvoice`\n",
        );
        write(
            root,
            "prompts/web/checkout.prompt.md",
            "# Checkout\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `submit` | `{}` | `{ ok: bool }` | `billing.closeInvoice` |\n",
        );
        write(
            root,
            "user_stories/checkout.md",
            "# Checkout\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
        );
        write(
            root,
            "tests/checkout.json",
            &json!({
                "entry_path": "prompts/web/checkout.prompt.md",
                "simulation": {
                    "billing.closeInvoice": {
                        "action": "fixture.lookup",
                        "cases": [{"args": {"invoiceId": "inv-1"}, "result": {"ok": true}}]
                    }
                },
                "steps": [{"id": "s1", "op": "submit", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}]
            })
            .to_string(),
        );
        let (code, doc) = lint(root);
        assert_eq!(
            code, 1,
            "unrelated same-part caller must not disable Guard 4c: {doc:#}"
        );
        assert!(
            doc["findings"]
                .as_array()
                .unwrap()
                .iter()
                .any(|f| f["code"] == "mocked-port-owner-mismatch" && f["severity"] == "error"),
            "expected blocking mocked-port-owner-mismatch: {doc:#}"
        );
    }

    // 5. Opus P1-5: Guard 4a must respect cross-part callee `## External ports` declaration so Guard 4c still runs!
    {
        let dir = tempdir().unwrap();
        let root = dir.path();
        write(
            root,
            "prompts/billing/invoices.prompt.md",
            "# Invoices\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `closeInvoice` | `{ invoice_id: text }` | `{ ok: bool }` |\n",
        );
        write(
            root,
            "prompts/payments/pay.prompt.md",
            "# Pay\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `process` | `{}` | `{ ok: bool }` | `billing.closeInvoice` |\n\n## External ports\n\n- `billing.closeInvoice`\n\n## Dependencies\n\n- [Invoices](../billing/invoices.prompt.md)\n",
        );
        write(
            root,
            "prompts/billing/checkout.prompt.md",
            "# Checkout\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `run` | `{}` | `{ ok: bool }` | `pay.process` |\n\n## Dependencies\n\n- [Pay](../payments/pay.prompt.md)\n",
        );
        write(
            root,
            "user_stories/checkout.md",
            "# Checkout\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
        );
        write(
            root,
            "tests/checkout.json",
            &json!({
                "entry_path": "prompts/billing/checkout.prompt.md",
                "simulation": {
                    "pay.process": {"action": "port.prompt", "target": "prompts/payments/pay.prompt.md#process"},
                    "billing.closeInvoice": {
                        "action": "fixture.lookup",
                        "cases": [{"args": {"invoiceId": "inv-1"}, "result": {"ok": true}}]
                    }
                },
                "steps": [{"id": "s1", "op": "run", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}]
            })
            .to_string(),
        );
        let (code, doc) = lint(root);
        assert_eq!(
            code, 1,
            "cross-part callee declaration must let Guard 4c catch bad key: {doc:#}"
        );
        let codes: Vec<&str> = doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|f| f["code"].as_str())
            .collect();
        assert!(codes.contains(&"mocked-port-owner-mismatch"), "{codes:?}");
        assert!(!codes.contains(&"mocked-port-owner-shadow"), "{codes:?}");
    }

    // 6. Astra P1 #11 + Opus P1-6: Guard 4b respects entry-prompt wrapper calling port AND
    //    never manufactures a unique linked owner by dropping another step's entry prompt.
    {
        let dir = tempdir().unwrap();
        let root = dir.path();
        write(
            root,
            "prompts/mail/gateway.prompt.md",
            "# Gateway\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `send` | `{ recipient: text }` | `{ message_id: text }` | `mail.send` |\n\n## Dependencies\n\n- [Staff](staff.prompt.md)\n",
        );
        write(
            root,
            "prompts/mail/staff.prompt.md",
            "# Staff\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `send` | `{ recipient: text }` | `{ ok: bool }` |\n",
        );
        write(
            root,
            "user_stories/mail.md",
            "# Mail\n\n## Acceptance criteria\n\n1. **ok** Sends.\n",
        );
        write(
            root,
            "tests/mail.json",
            &json!({
                "entry_path": "prompts/mail/gateway.prompt.md",
                "simulation": {
                    "mail.send": {
                        "action": "fixture.lookup",
                        "cases": [{"args": {"to": "a@b.com"}, "result": {"message_id": "m1"}}]
                    }
                },
                "steps": [{"id": "s1", "op": "send", "input": {}, "checks": {"ok": [["result", "/message_id", "=", "m1"]]}}]
            })
            .to_string(),
        );
        let (code, doc) = lint(root);
        assert_eq!(code, 0, "{doc:#}");
        assert!(
            !doc["findings"]
                .as_array()
                .unwrap()
                .iter()
                .any(|f| f["code"] == "mocked-port-return-shape"),
            "entry wrapper calling mail.send must not get false Guard 4b warning: {doc:#}"
        );
    }

    // 7. Astra P1 #7: malformed world.write sets `has_unknown_effects = true` in core binding analyzer.
    let bad_write = analyze_compiled_binding(
        &json!({"action": "world.write", "world_pointer": "not-a-pointer"}),
    )
    .unwrap();
    assert!(
        bad_write.has_unknown_effects,
        "malformed write pointer must fail open: {bad_write:?}"
    );

    // 8. Opus P1-4: `pdd lint contracts/seed.json` MUST actually lint its dependent scenario (not count 1 and skip!).
    {
        let dir = tempdir().unwrap();
        let root = dir.path();
        write(
            root,
            "prompts/app.prompt.md",
            "# App\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ ok: bool }` |\n",
        );
        write(
            root,
            "user_stories/app.md",
            "# App\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
        );
        write(root, "contracts/seed.json", "{ broken json");
        write(
            root,
            "tests/app.json",
            &json!({
                "entry_path": "prompts/app.prompt.md",
                "initial_world": {"$seed": "contracts/seed.json"},
                "steps": [{"id": "s1", "op": "run", "input": {}, "checks": {"ok": [["result", "/ok", "=", true]]}}]
            })
            .to_string(),
        );
        let words = ["contracts/seed.json".to_string()];
        let mut req = LocalLintRequest::new(root, &words);
        req.json = true;
        let mut out = String::new();
        let mut err = String::new();
        let code = run_local_lint_buffered(&req, &mut out, &mut err);
        let doc: Value = serde_json::from_str(&out).unwrap();
        assert_eq!(code, 1, "pdd lint contracts/seed.json must fail on broken seed JSON via dependent test: {doc:#}");
    }

    // 9. Astra P1 #10 + Opus P1-3: `--diff` selects dependent scenarios when EITHER a nested
    //    seed inside an external seed file changes OR a scenario-relative seed file is deleted!
    {
        let dir = tempdir().unwrap();
        let root = dir.path();
        let git = |args: &[&str]| {
            let st = std::process::Command::new("git")
                .args(args)
                .current_dir(root)
                .env("GIT_AUTHOR_NAME", "T")
                .env("GIT_AUTHOR_EMAIL", "t@t")
                .env("GIT_COMMITTER_NAME", "T")
                .env("GIT_COMMITTER_EMAIL", "t@t")
                .status()
                .unwrap();
            assert!(st.success(), "git {args:?}");
        };
        write(
            root,
            "prompts/ledger.prompt.md",
            "# Ledger\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{ x: int }` | `{ ok: bool }` |\n",
        );
        write(
            root,
            "user_stories/ledger.md",
            "# Ledger\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
        );
        write(root, "contracts/inner.json", r#"{"v": 1}"#);
        write(
            root,
            "contracts/outer.json",
            r#"{"nested": {"$seed": "contracts/inner.json"}}"#,
        );
        write(root, "tests/ledger/seeds/x.json", r#"{"x": 1}"#);
        write(
            root,
            "tests/ledger/flow.json",
            &json!({
                "story_path": "user_stories/ledger.md",
                "entry_path": "prompts/ledger.prompt.md",
                "initial_world": {"$seed": "contracts/outer.json"},
                "steps": [{
                    "id": "s1",
                    "op": "run",
                    "input": {"$seed": "seeds/x.json"},
                    "checks": {"ok": [["result", "/ok", "=", true]]}
                }]
            })
            .to_string(),
        );
        git(&["init", "-q"]);
        git(&["add", "-A"]);
        git(&["commit", "-qm", "init"]);

        // 9a. Delete the nested seed `contracts/inner.json` -> `--diff` must select tests/ledger/flow.json and fail!
        std::fs::remove_file(root.join("contracts/inner.json")).unwrap();
        let mut req_a = LocalLintRequest::new(root, &[]);
        req_a.json = true;
        req_a.diff = Some(Some("HEAD"));
        req_a.base_ref = Some("HEAD");
        let (mut out_a, mut err_a) = (String::new(), String::new());
        let code_a = run_local_lint_buffered(&req_a, &mut out_a, &mut err_a);
        let doc_a: Value = serde_json::from_str(&out_a).unwrap();
        assert_eq!(
            code_a, 1,
            "deleting nested seed inside external seed must fail --diff: {doc_a:#}"
        );

        // Restore inner.json, now delete scenario-relative `tests/ledger/seeds/x.json`!
        write(root, "contracts/inner.json", r#"{"v": 1}"#);
        std::fs::remove_file(root.join("tests/ledger/seeds/x.json")).unwrap();
        let mut req_b = LocalLintRequest::new(root, &[]);
        req_b.json = true;
        req_b.diff = Some(Some("HEAD"));
        req_b.base_ref = Some("HEAD");
        let (mut out_b, mut err_b) = (String::new(), String::new());
        let code_b = run_local_lint_buffered(&req_b, &mut out_b, &mut err_b);
        let doc_b: Value = serde_json::from_str(&out_b).unwrap();
        assert_eq!(
            code_b, 1,
            "deleting scenario-relative seed file must fail --diff: {doc_b:#}"
        );
        assert!(
            doc_b["findings"]
                .as_array()
                .unwrap()
                .iter()
                .any(|f| f["code"] == "seed-file-missing"),
            "expected seed-file-missing on deleted relative seed: {doc_b:#}"
        );
    }
}
