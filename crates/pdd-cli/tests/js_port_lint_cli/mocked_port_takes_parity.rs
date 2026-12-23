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
