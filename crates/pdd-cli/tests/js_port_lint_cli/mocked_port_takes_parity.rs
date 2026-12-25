use super::*;

fn setup_checkout_repo(s: &Sandbox) {
    s.init("main");
    s.write(
        "prompts/billing/invoices.prompt.md",
        "# Billing invoices\n\nCloses invoices once payment settles.\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `closeInvoice` | `{ invoice_id: text, mode?: \"soft\" \\| \"hard\", reason?: text }` | `{ closed: bool }` | `not_found` | — |\n\n</details>\n\n### `closeInvoice`\n\n**Closes the named invoice.**\n",
    );
    s.write(
        "prompts/web/checkout.prompt.md",
        "# Checkout\n\nSubmits checkout and closes the matching billing invoice.\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `submit` | `{ invoice_id: text }` | `{ ok: bool }` | `billing_error` | `billing.closeInvoice` |\n\n## External ports\n\n- `billing.closeInvoice`\n\n</details>\n\n### `submit`\n\n**Calls `billing.closeInvoice` and reports whether checkout succeeded.**\n",
    );
    s.write(
        "user_stories/checkout.md",
        "# Complete checkout\n\nAs a buyer, I want checkout to close my invoice, so that my order completes.\n\n## Acceptance criteria\n\n1. **close-invoice** Submitting checkout closes the invoice and returns ok.\n2. **handle-failure** When billing refuses to close, checkout returns ok false.\n",
    );
}

#[test]
fn cli_lint_rejects_unknown_takes_arg_keys_and_passes_when_aligned() {
    let s = Sandbox::new();
    setup_checkout_repo(&s);

    // 1. Misspelled top-level key (`invoiceId` instead of `invoice_id`) fails offline lint.
    s.write_json(
        "tests/checkout.json",
        &json!({
            "entry_path": "prompts/web/checkout.prompt.md",
            "initial_world": {},
            "simulation": {
                "billing.closeInvoice": {
                    "action": "fixture.lookup",
                    "result_value_pointer": "",
                    "result_template": null,
                    "cases": [
                        { "args": { "invoiceId": "inv-1" }, "result": { "closed": true } }
                    ]
                }
            },
            "steps": [
                {
                    "id": "submit-ok",
                    "op": "submit",
                    "input": { "invoice_id": "inv-1" },
                    "checks": {
                        "close-invoice": [["result", "/ok", "=", true]],
                        "handle-failure": [["result", "/ok", "=", true]]
                    }
                }
            ]
        }),
    );
    let bad = s.run(&["lint", "--json"]);
    assert_eq!(bad.code, 1, "{bad:?}");
    let bad_doc = bad.json();
    let mismatches: Vec<&Value> = bad_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "mocked-port-owner-mismatch")
        .collect();
    assert_eq!(mismatches.len(), 1, "{bad_doc:#}");
    assert_eq!(mismatches[0]["severity"], "error");
    assert_eq!(mismatches[0]["path"], "tests/checkout.json");
    let msg = mismatches[0]["message"].as_str().unwrap();
    assert!(msg.contains("invoiceId"), "{msg}");
    assert!(
        msg.contains("prompts/billing/invoices.prompt.md#closeInvoice"),
        "{msg}"
    );

    // 2. Step-level simulation_overrides array form with undeclared arg key also fails.
    s.write_json(
        "tests/checkout.json",
        &json!({
            "entry_path": "prompts/web/checkout.prompt.md",
            "initial_world": {},
            "simulation": {
                "billing.closeInvoice": {
                    "action": "fixture.lookup",
                    "result_value_pointer": "",
                    "result_template": null,
                    "cases": [
                        { "args": { "invoice_id": "inv-1" }, "result": { "closed": true } }
                    ]
                }
            },
            "steps": [
                {
                    "id": "submit-ok",
                    "op": "submit",
                    "input": { "invoice_id": "inv-1" },
                    "checks": { "close-invoice": [["result", "/ok", "=", true]] }
                },
                {
                    "id": "submit-fail",
                    "op": "submit",
                    "input": { "invoice_id": "inv-2" },
                    "simulation_overrides": [
                        {
                            "operation": "billing.closeInvoice",
                            "criterion_id": "handle-failure",
                            "failure_quote": "When billing refuses to close",
                            "reason": "simulate billing refusal",
                            "binding": {
                                "action": "fixture.lookup",
                                "result_value_pointer": "",
                                "result_template": null,
                                "cases": [
                                    { "args": { "invoice_id": "inv-2", "stale_flag": true }, "result": { "closed": false } }
                                ]
                            }
                        }
                    ],
                    "checks": { "handle-failure": [["result", "/ok", "=", false]] }
                }
            ]
        }),
    );
    let override_bad = s.run(&["lint", "--json"]);
    assert_eq!(override_bad.code, 1, "{override_bad:?}");
    let override_doc = override_bad.json();
    let override_mismatches: Vec<&Value> = override_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "mocked-port-owner-mismatch")
        .collect();
    assert_eq!(override_mismatches.len(), 1, "{override_doc:#}");
    assert!(
        override_mismatches[0]["message"]
            .as_str()
            .unwrap()
            .contains("stale_flag"),
        "{override_doc:#}"
    );

    // 3. Valid subset, optional key, and empty `{}` args pass with 0 errors.
    s.write_json(
        "tests/checkout.json",
        &json!({
            "entry_path": "prompts/web/checkout.prompt.md",
            "initial_world": {},
            "simulation": {
                "billing.closeInvoice": {
                    "action": "fixture.lookup",
                    "result_value_pointer": "",
                    "result_template": null,
                    "cases": [
                        { "args": { "invoice_id": "inv-1" }, "result": { "closed": true } },
                        { "args": { "invoice_id": "inv-2", "mode": "hard", "reason": "settled" }, "result": { "closed": false } },
                        { "args": {}, "result": { "closed": false } }
                    ]
                }
            },
            "steps": [
                {
                    "id": "submit-ok",
                    "op": "submit",
                    "input": { "invoice_id": "inv-1" },
                    "checks": { "close-invoice": [["result", "/ok", "=", true]] }
                },
                {
                    "id": "submit-fail",
                    "op": "submit",
                    "input": { "invoice_id": "inv-2" },
                    "checks": { "handle-failure": [["result", "/ok", "=", false]] }
                }
            ]
        }),
    );
    let good = s.run(&["lint", "--json"]);
    assert_eq!(good.code, 0, "{good:?}");
    assert_eq!(good.json()["ok"], json!(true), "{good:?}");
}

#[test]
fn cli_lint_skips_labeled_prose_union_objects_open_without_comma_and_non_interface_tables() {
    let s = Sandbox::new();
    s.init("main");
    s.write(
        "prompts/svc/safety.prompt.md",
        concat!(
            "# Safety service\n\n",
            "Exercises false-positive safety shapes for Takes parsing.\n\n",
            "<details>\n",
            "<summary>Inputs, outputs &amp; dependencies</summary>\n\n",
            "## Interface\n\n",
            "| Operation | Takes | Returns | Errors | Calls |\n",
            "|---|---|---|---|---|\n",
            "| `labeled_opts` | Options: fast, safe | `{ ok: bool }` | — | — |\n",
            "| `labeled_body` | Body: email, password | `{ ok: bool }` | — | — |\n",
            "| `union_input` | `{ a: text } \\| { b: text }` | `{ ok: bool }` | — | — |\n",
            "| `open_nocomma` | `{ user_id: text ... }` | `{ ok: bool }` | — | — |\n\n",
            "| Error | Example |\n",
            "|---|---|\n",
            "| `error_row_op` | `{ fake_key: text }` |\n\n",
            "| Notes | Operation | Takes |\n",
            "|---|---|---|\n",
            "| Reordered | `reordered_op` | `{ expected_key: text }` |\n\n",
            "</details>\n\n",
            "### `labeled_opts`\n\n**Runs labeled_opts.**\n\n",
            "### `labeled_body`\n\n**Runs labeled_body.**\n\n",
            "### `union_input`\n\n**Runs union_input.**\n\n",
            "### `open_nocomma`\n\n**Runs open_nocomma.**\n\n",
            "### `error_row_op`\n\n**Runs error_row_op.**\n\n",
            "### `reordered_op`\n\n**Runs reordered_op.**\n",
        ),
    );
    s.write(
        "prompts/web/caller.prompt.md",
        concat!(
            "# Caller\n\n",
            "Calls safety service operations.\n\n",
            "<details>\n",
            "<summary>Inputs, outputs &amp; dependencies</summary>\n\n",
            "## Interface\n\n",
            "| Operation | Takes | Returns | Errors | Calls |\n",
            "|---|---|---|---|---|\n",
            "| `run` | `{}` | `{ ok: bool }` | — | `svc.labeled_opts`, `svc.labeled_body`, `svc.union_input`, `svc.open_nocomma`, `svc.error_row_op`, `svc.reordered_op` |\n\n",
            "## External ports\n\n",
            "- `svc.labeled_opts`\n",
            "- `svc.labeled_body`\n",
            "- `svc.union_input`\n",
            "- `svc.open_nocomma`\n",
            "- `svc.error_row_op`\n",
            "- `svc.reordered_op`\n\n",
            "</details>\n\n",
            "### `run`\n\n**Calls safety service.**\n",
        ),
    );
    s.write(
        "user_stories/caller.md",
        "# Run caller\n\nAs an operator, I want caller mocks to lint cleanly, so that valid prose and union schemas never false-fail.\n\n## Acceptance criteria\n\n1. **run-ok** Running caller succeeds.\n",
    );

    // 1. All 4 P1 shapes + valid reordered_op must pass with 0 errors.
    s.write_json(
        "tests/caller.json",
        &json!({
            "entry_path": "prompts/web/caller.prompt.md",
            "initial_world": {},
            "simulation": {
                "svc.labeled_opts": {
                    "action": "fixture.lookup",
                    "result_value_pointer": "",
                    "result_template": null,
                    "cases": [{ "args": { "fast": true }, "result": { "ok": true } }]
                },
                "svc.labeled_body": {
                    "action": "fixture.lookup",
                    "result_value_pointer": "",
                    "result_template": null,
                    "cases": [{ "args": { "email": "a@b.c", "password": "secret" }, "result": { "ok": true } }]
                },
                "svc.union_input": {
                    "action": "fixture.lookup",
                    "result_value_pointer": "",
                    "result_template": null,
                    "cases": [{ "args": { "b": "branch-b" }, "result": { "ok": true } }]
                },
                "svc.open_nocomma": {
                    "action": "fixture.lookup",
                    "result_value_pointer": "",
                    "result_template": null,
                    "cases": [{ "args": { "user_id": "u1", "extra": 42 }, "result": { "ok": true } }]
                },
                "svc.error_row_op": {
                    "action": "fixture.lookup",
                    "result_value_pointer": "",
                    "result_template": null,
                    "cases": [{ "args": { "anything": true }, "result": { "ok": true } }]
                },
                "svc.reordered_op": {
                    "action": "fixture.lookup",
                    "result_value_pointer": "",
                    "result_template": null,
                    "cases": [{ "args": { "expected_key": "ok" }, "result": { "ok": true } }]
                }
            },
            "steps": [
                {
                    "id": "run-1",
                    "op": "run",
                    "input": {},
                    "checks": { "run-ok": [["result", "/ok", "=", true]] }
                }
            ]
        }),
    );
    let clean = s.run(&["lint", "--json"]);
    assert_eq!(clean.code, 0, "{clean:?}");
    assert_eq!(clean.json()["ok"], json!(true), "{clean:?}");

    // 2. Genuine mismatch on the reordered second Operation/Takes table still fails cleanly.
    s.write_json(
        "tests/caller.json",
        &json!({
            "entry_path": "prompts/web/caller.prompt.md",
            "initial_world": {},
            "simulation": {
                "svc.labeled_opts": {
                    "action": "fixture.lookup",
                    "result_value_pointer": "",
                    "result_template": null,
                    "cases": [{ "args": { "fast": true }, "result": { "ok": true } }]
                },
                "svc.labeled_body": {
                    "action": "fixture.lookup",
                    "result_value_pointer": "",
                    "result_template": null,
                    "cases": [{ "args": { "email": "a@b.c", "password": "secret" }, "result": { "ok": true } }]
                },
                "svc.union_input": {
                    "action": "fixture.lookup",
                    "result_value_pointer": "",
                    "result_template": null,
                    "cases": [{ "args": { "b": "branch-b" }, "result": { "ok": true } }]
                },
                "svc.open_nocomma": {
                    "action": "fixture.lookup",
                    "result_value_pointer": "",
                    "result_template": null,
                    "cases": [{ "args": { "user_id": "u1", "extra": 42 }, "result": { "ok": true } }]
                },
                "svc.error_row_op": {
                    "action": "fixture.lookup",
                    "result_value_pointer": "",
                    "result_template": null,
                    "cases": [{ "args": { "anything": true }, "result": { "ok": true } }]
                },
                "svc.reordered_op": {
                    "action": "fixture.lookup",
                    "result_value_pointer": "",
                    "result_template": null,
                    "cases": [{ "args": { "wrong_key": "nope" }, "result": { "ok": true } }]
                }
            },
            "steps": [
                {
                    "id": "run-1",
                    "op": "run",
                    "input": {},
                    "checks": { "run-ok": [["result", "/ok", "=", true]] }
                }
            ]
        }),
    );
    let bad = s.run(&["lint", "--json"]);
    assert_eq!(bad.code, 1, "{bad:?}");
    let bad_doc = bad.json();
    let mismatches: Vec<&Value> = bad_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "mocked-port-owner-mismatch")
        .collect();
    assert_eq!(mismatches.len(), 1, "{bad_doc:#}");
    let msg = mismatches[0]["message"].as_str().unwrap();
    assert!(
        msg.contains("wrong_key") && msg.contains("reordered_op"),
        "{msg}"
    );
}
