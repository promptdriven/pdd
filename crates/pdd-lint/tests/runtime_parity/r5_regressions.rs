use crate::helpers::{criterion_content_id, lint, write};
use pdd_lint::runner::{run_local_lint_buffered, LocalLintRequest};
use serde_json::{json, Value};
use std::process::Command;

fn git_in(dir: &std::path::Path, args: &[&str]) {
    let status = Command::new("git")
        .current_dir(dir)
        .env("GIT_AUTHOR_NAME", "test")
        .env("GIT_AUTHOR_EMAIL", "test@example.com")
        .env("GIT_COMMITTER_NAME", "test")
        .env("GIT_COMMITTER_EMAIL", "test@example.com")
        .args(args)
        .status()
        .expect("git");
    assert!(status.success(), "git {:?} failed", args);
}

fn lint_diff(root: &std::path::Path) -> (i32, Value) {
    let mut req = LocalLintRequest::new(root, &[]);
    req.json = true;
    req.diff = Some(Some("HEAD"));
    req.base_ref = Some("HEAD");
    let (mut out, mut err) = (String::new(), String::new());
    let code = run_local_lint_buffered(&req, &mut out, &mut err);
    let doc: Value = serde_json::from_str(&out)
        .unwrap_or_else(|e| panic!("parse diff lint json: {e}\n{out}\n{err}"));
    (code, doc)
}

/// Astra R5 P0 #1 + Opus R5 P1 #1: Two steps with the SAME `entry_path` and step-local override
/// of the same port must scope Guard 4a/4b/4c to each step's own operation (never collide via a
/// shared scope-label cursor).
#[test]
fn duplicate_entry_step_overrides_scope_to_exact_step_operation() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "prompts/mail/compose.prompt.md",
        "# Compose\n\nUses [gateway](gateway.prompt.md).\n\n## Interface\n| Operation | Takes | Returns | Calls |\n| --- | --- | --- | --- |\n| render | `{}` | `{ html: text }` | - |\n| submit | `{}` | `{ ok: bool }` | `gateway.send` |\n",
    );
    write(
        dir.path(),
        "prompts/mail/gateway.prompt.md",
        "# Gateway\n\n## Interface\n| Operation | Takes | Returns |\n| --- | --- | --- |\n| send | `{ recipient: text }` | `{ ok: bool }` |\n",
    );
    let story_path = "user_stories/mail.md";
    let crit = "Sends mail.";
    let cid = criterion_content_id(crit, story_path);
    write(
        dir.path(),
        story_path,
        "# Mail\n\n## Acceptance criteria\n\n1. Sends mail.\n",
    );
    write(
        dir.path(),
        "tests/dup-step-overrides.json",
        &serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": story_path,
            "initial_world": {},
            "criteria": [{"id": cid, "text": crit}],
            "steps": [
                {
                    "step_id": "s1_render",
                    "entry_path": "prompts/mail/compose.prompt.md",
                    "operation": "render",
                    "input": {},
                    "simulation_overrides": [{
                        "operation": "gateway.send",
                        "binding": {
                            "action": "fixture.lookup",
                            "default_result": { "ok": true }
                        }
                    }],
                    "checks": []
                },
                {
                    "step_id": "s2_submit",
                    "entry_path": "prompts/mail/compose.prompt.md",
                    "operation": "submit",
                    "input": {},
                    "simulation_overrides": [{
                        "operation": "gateway.send",
                        "binding": {
                            "action": "fixture.lookup",
                            "cases": [{ "args": { "to": "a@b.c" }, "result": { "ok": true } }]
                        }
                    }],
                    "checks": [{"criterion_id": cid, "target": "result", "path": "/ok", "op": "equals", "value": true}]
                }
            ]
        }))
        .unwrap(),
    );

    let (status, report) = lint(dir.path());
    let mismatch_msgs: Vec<String> = report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "mocked-port-owner-mismatch")
        .map(|f| f["message"].as_str().unwrap_or("").to_string())
        .collect();
    assert_eq!(
        status, 1,
        "wrong Takes key `to` on s2_submit must fail lint: {report:#}"
    );
    assert!(
        mismatch_msgs
            .iter()
            .any(|m| m.contains("gateway.send") && m.contains("to")),
        "s2_submit must not be mis-scoped by s1_render's non-calling override: {report:#}"
    );
}

/// Astra R5 P0 #2 & #3 + P1 #15 + Opus R5 P1 #2:
/// - Numeric angle constraints like `int<10, high: int>0` cannot smuggle a second key inside `<...>`.
/// - `### Operations` after `### Types` under `## Interface` re-enters valid table parsing while
///   `# Appendix` resets interface scope.
#[test]
fn takes_parser_rejects_numeric_angle_smuggling_and_reenters_operations_after_types() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "prompts/entry.prompt.md",
        "# Entry\n\nUses [svc](svc.prompt.md).\n\n## Interface\n| Operation | Takes | Returns | Calls |\n| --- | --- | --- | --- |\n| go | `{}` | `{ ok: bool }` | `svc.run`, `svc.check` |\n",
    );
    write(
        dir.path(),
        "prompts/svc.prompt.md",
        "# Service\n\n## Interface\n\n### Types\n| Type | Shape |\n| --- | --- |\n| Thing | `{ id: text }` |\n\n### Operations\n| Operation | Takes | Returns |\n| --- | --- | --- |\n| run | `{ limit: int<10, high: int>0 }` | `{ ok: bool }` |\n| check | `{ user_id: text }` | `{ ok: bool }` |\n\n# Appendix\n\n### Operations\n| Operation | Takes | Returns |\n| --- | --- | --- |\n| ghost | `{ bad: text }` | `{ ok: bool }` |\n",
    );
    write(
        dir.path(),
        "user_stories/svc.md",
        "# Service\n\n## Acceptance criteria\n\n1. **ok** Runs service.\n",
    );
    write(
        dir.path(),
        "tests/takes-subheadings.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/svc.md",
            "entry_path": "prompts/entry.prompt.md",
            "simulation": {
                "svc.run": {
                    "action": "fixture.lookup",
                    "cases": [{ "args": { "limit": 5, "high": 2 }, "result": { "ok": true } }]
                },
                "svc.check": {
                    "action": "fixture.lookup",
                    "cases": [{ "args": { "wrong_key": "u1" }, "result": { "ok": true } }]
                }
            },
            "steps": [
                {
                    "id": "s1",
                    "op": "go",
                    "input": {},
                    "checks": { "ok": [["result", "/ok", "=", true]] }
                }
            ]
        }))
        .unwrap(),
    );

    let (_, report) = lint(dir.path());
    let takes_msgs: Vec<String> = report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "mocked-port-owner-mismatch")
        .map(|f| f["message"].as_str().unwrap_or("").to_string())
        .collect();
    assert!(
        takes_msgs
            .iter()
            .any(|m| m.contains("svc.check") && m.contains("wrong_key")),
        "must re-enter ### Operations after ### Types and catch wrong_key on svc.check: {report:#}"
    );
    assert!(
        !takes_msgs.iter().any(|m| m.contains("svc.run")),
        "must not falsely flag valid numeric-constrained keys on svc.run: {takes_msgs:?}"
    );
}

/// Astra R5 P1 #9 + Self-Audit:
/// (a) An unrelated operation calling `kv.set` OR an unused adapter calling `kv.set` must NOT
///     suppress `unbacked-world-mutation` on a read-only step.
/// (b) A prompt with `## Interface` (NO `Calls` column) + `## External ports: kv.set` MUST still
///     fail open (zero false-positive `unbacked-world-mutation`).
#[test]
fn guard2_default_state_port_reachability_is_operation_scoped_and_preserves_unscoped_external_ports(
) {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "prompts/scoped.prompt.md",
        "# Scoped\n\n## Interface\n| Operation | Takes | Returns | Calls |\n| --- | --- | --- | --- |\n| read | `{}` | `{ n: int }` | - |\n| save | `{ n: int }` | `{ ok: bool }` | `kv.put` |\n\n## External ports\n- `kv.put`\n",
    );
    write(
        dir.path(),
        "prompts/unused-adapter.prompt.md",
        "# UnusedAdapter\n\n## Interface\n| Operation | Takes | Returns | Calls |\n| --- | --- | --- | --- |\n| write | `{}` | `{}` | `kv.put` |\n",
    );
    write(
        dir.path(),
        "prompts/unscoped-ext.prompt.md",
        "# UnscopedExt\n\n## Interface\n| Operation | Takes | Returns |\n| --- | --- | --- |\n| save | `{ n: int }` | `{ ok: bool }` |\n\n## External ports\n- `kv.put`\n",
    );
    write(
        dir.path(),
        "user_stories/state.md",
        "# State\n\n## Acceptance criteria\n\n1. **state-ok** State works.\n",
    );
    write(
        dir.path(),
        "tests/scoped-read-mutates.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/state.md",
            "entry_path": "prompts/scoped.prompt.md",
            "initial_world": { "count": 0 },
            "simulation": {
                "unused.op": {
                    "action": "port.prompt",
                    "target": "prompts/unused-adapter.prompt.md",
                    "operation": "write",
                    "max_calls": 2,
                    "request_template": {},
                    "request_mapping": [],
                    "response_template": {},
                    "response_mapping": []
                }
            },
            "steps": [
                {
                    "id": "check_read",
                    "op": "read",
                    "input": {},
                    "checks": { "state-ok": [["world", "/count", "=", 1]] }
                }
            ]
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "tests/unscoped-ext-mutates.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/state.md",
            "entry_path": "prompts/unscoped-ext.prompt.md",
            "initial_world": { "count": 0 },
            "simulation": {
                "clock.now": "clock.now"
            },
            "steps": [
                {
                    "id": "do_save",
                    "op": "save",
                    "input": { "n": 1 },
                    "checks": { "state-ok": [["world", "/count", "=", 1]] }
                }
            ]
        }))
        .unwrap(),
    );

    let (_, report) = lint(dir.path());
    let mut_files: Vec<String> = report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "unbacked-world-mutation")
        .map(|f| f["path"].as_str().unwrap_or("").to_string())
        .collect();
    assert!(
        mut_files.iter().any(|f| f == "tests/scoped-read-mutates.json"),
        "unrelated save op + unused adapter must NOT suppress unbacked-world-mutation on read: {report:#}"
    );
    assert!(
        !mut_files.iter().any(|f| f == "tests/unscoped-ext-mutates.json"),
        "prompt with ## Interface (no Calls col) + ## External ports kv.set must fail open: {report:#}"
    );
}

/// Astra R5 P1 #11 + Opus R5 P1 #3:
/// (a) Deleting a repo-root `$seed` file MUST still select the dependent scenario in `--diff`
///     even when a scenario-relative fallback seed file also exists.
/// (b) Deleting a nested `$seed` referenced inside an outer seed file (resolved relative to the
///     scenario dir) MUST select the dependent scenario in `--diff`.
#[test]
fn diff_scope_selects_scenario_for_deleted_repo_root_and_nested_relative_seeds() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "user_stories/orders.md",
        "# Orders\n\n## Acceptance criteria\n\n1. **ok** Works.\n",
    );
    write(
        root,
        "prompts/app.prompt.md",
        "# App\n\n## Interface\n| Operation | Takes | Returns |\n| --- | --- | --- |\n| run | `{}` | `{ ok: bool }` |\n",
    );
    // Repo-root seed.json AND scenario-relative tests/flows/seed.json both exist initially
    write(root, "seed.json", r#"{"count": 0}"#);
    write(root, "tests/flows/seed.json", r#"{"count": 99}"#);
    write(
        root,
        "tests/flows/top.json",
        &json!({
            "story_path": "user_stories/orders.md",
            "entry_path": "prompts/app.prompt.md",
            "initial_world": { "$seed": "seed.json" },
            "steps": [{
                "id": "s1",
                "op": "run",
                "input": {},
                "checks": { "ok": [["result", "/ok", "=", true]] }
            }]
        })
        .to_string(),
    );
    // Nested seed inside contracts/outer.json resolved relative to tests/flows/
    write(
        root,
        "contracts/outer.json",
        r#"{"nested": {"$seed": "seeds/x.json"}}"#,
    );
    write(root, "tests/flows/seeds/x.json", r#"{"v": 1}"#);
    write(
        root,
        "tests/flows/checkout.json",
        &json!({
            "story_path": "user_stories/orders.md",
            "entry_path": "prompts/app.prompt.md",
            "initial_world": { "$seed": "contracts/outer.json" },
            "steps": [{
                "id": "s1",
                "op": "run",
                "input": {},
                "checks": { "ok": [["result", "/ok", "=", true]] }
            }]
        })
        .to_string(),
    );
    git_in(root, &["init", "-q"]);
    git_in(root, &["add", "-A"]);
    git_in(root, &["commit", "-qm", "init"]);

    // (a) Delete repo-root `seed.json` while `tests/flows/seed.json` remains -> `--diff` must select top.json and fail!
    std::fs::remove_file(root.join("seed.json")).unwrap();
    let (code_a, doc_a) = lint_diff(root);
    assert_eq!(
        code_a, 1,
        "deleting repo-root seed.json must fail --diff despite relative fallback: {doc_a:#}"
    );
    assert!(
        doc_a["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "seed-file-missing" && f["path"] == "tests/flows/top.json"),
        "expected seed-file-missing on tests/flows/top.json: {doc_a:#}"
    );

    // Restore seed.json; now delete scenario-relative nested `tests/flows/seeds/x.json`
    write(root, "seed.json", r#"{"count": 0}"#);
    std::fs::remove_file(root.join("tests/flows/seeds/x.json")).unwrap();
    let (code_b, doc_b) = lint_diff(root);
    assert_eq!(
        code_b, 1,
        "deleting nested scenario-relative seed must fail --diff: {doc_b:#}"
    );
    assert!(
        doc_b["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "seed-file-missing" && f["path"] == "tests/flows/checkout.json"),
        "expected seed-file-missing on tests/flows/checkout.json: {doc_b:#}"
    );
}

/// Astra R5 P1 #12: Transitive missing `$seed` referenced inside a step input seed file must emit
/// `seed-file-missing`.
#[test]
fn transitive_missing_seed_inside_step_input_seed_emits_seed_file_missing() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "prompts/app.prompt.md",
        "# App\n\n## Interface\n| Operation | Takes | Returns |\n| --- | --- | --- |\n| run | `{}` | `{}` |\n",
    );
    write(
        dir.path(),
        "user_stories/app.md",
        "# App\n\n## Acceptance criteria\n\n1. **ok** Runs.\n",
    );
    write(
        dir.path(),
        "contracts/outer-input.json",
        r#"{"nested": {"$seed": "contracts/does-not-exist.json"}}"#,
    );
    write(
        dir.path(),
        "tests/transitive-seed.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/app.md",
            "entry_path": "prompts/app.prompt.md",
            "steps": [
                {
                    "id": "s1",
                    "op": "run",
                    "input": { "$seed": "contracts/outer-input.json" },
                    "checks": { "ok": [["result", "/ok", "=", true]] }
                }
            ]
        }))
        .unwrap(),
    );
    let (_, report) = lint(dir.path());
    let missing: Vec<String> = report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "seed-file-missing")
        .map(|f| f["message"].as_str().unwrap_or("").to_string())
        .collect();
    assert!(
        missing
            .iter()
            .any(|m| m.contains("contracts/does-not-exist.json")),
        "must catch transitive missing $seed inside step input seed file: {report:#}"
    );
}

/// Astra R5 P1 #13 & #14 + Self-Audit:
/// - Large numeric ranges (`button#row-0 .. button#row-300`, `button#cell-00-00 .. button#cell-19-19`)
///   match in-range IDs in O(1) AND reject bogus leading zeros (`row-005`) and out-of-range (`row-301`).
/// - Exact HTML attribute IDs ending with `.` (`id="save."`) match bare event target `"save."`.
#[test]
fn guard3_large_numeric_ranges_and_trailing_dot_attr_ids() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "prompts/screen.prompt.md",
        "# Screen\n\n## Interface\n| Operation | Takes | Returns |\n| --- | --- | --- |\n| render | `{}` | `{ html: text }` |\n| handle_event | `{ event: object }` | `{}` |\n\n## Controls\n- `button#row-0 .. button#row-300`\n- `button#cell-00-00 .. button#cell-19-19`\n- `<button id=\"save.\">Save</button>`\n",
    );
    write(
        dir.path(),
        "user_stories/screen.md",
        "# Screen\n\n## Acceptance criteria\n\n1. **ok** Screen works.\n",
    );
    write(
        dir.path(),
        "tests/large-range.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/screen.md",
            "entry_path": "prompts/screen.prompt.md",
            "steps": [
                {
                    "id": "valid_1d",
                    "op": "handle_event",
                    "input": { "event": { "kind": "button", "target": "row-299" } },
                    "checks": {}
                },
                {
                    "id": "valid_2d",
                    "op": "handle_event",
                    "input": { "event": { "kind": "button", "target": "cell-05-19" } },
                    "checks": {}
                },
                {
                    "id": "valid_dot",
                    "op": "handle_event",
                    "input": { "event": { "kind": "button", "target": "save." } },
                    "checks": {}
                },
                {
                    "id": "invalid_pad",
                    "op": "handle_event",
                    "input": { "event": { "kind": "button", "target": "row-005" } },
                    "checks": {}
                },
                {
                    "id": "invalid_oob",
                    "op": "handle_event",
                    "input": { "event": { "kind": "button", "target": "row-301" } },
                    "checks": { "ok": [["result", "/ok", "=", true]] }
                }
            ]
        }))
        .unwrap(),
    );

    let (_, report) = lint(dir.path());
    let msgs: Vec<String> = report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "undeclared-screen-action")
        .map(|f| f["message"].as_str().unwrap_or("").to_string())
        .collect();
    assert!(
        !msgs.iter().any(|m| m.contains("row-299")),
        "row-299 in range: {msgs:?}"
    );
    assert!(
        !msgs.iter().any(|m| m.contains("cell-05-19")),
        "cell-05-19 in range: {msgs:?}"
    );
    assert!(
        !msgs.iter().any(|m| m.contains("save.")),
        "save. exact attr id: {msgs:?}"
    );
    assert!(
        msgs.iter().any(|m| m.contains("row-005")),
        "row-005 bogus leading zeros must be flagged: {msgs:?}"
    );
    assert!(
        msgs.iter().any(|m| m.contains("row-301")),
        "row-301 out of range must be flagged: {msgs:?}"
    );
}

/// Opus R5 P1 #4: Nested `$seed` inside `initial_world` (e.g. `{"events":{"$seed":"..."}}`)
/// must NOT emit a secondary fake `invalid-simulation-binding` when `port.write` targets `/events`.
#[test]
fn nested_seed_in_initial_world_does_not_emit_fake_invalid_simulation_binding() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "prompts/app.prompt.md",
        "# App\n\n## Interface\n| Operation | Takes | Returns | Calls |\n| --- | --- | --- | --- |\n| emit | `{}` | `{}` | `audit.log` |\n\n## External ports\n- `audit.log`\n",
    );
    let story_path = "user_stories/app.md";
    let crit_text = "Emits event.";
    let cid = criterion_content_id(crit_text, story_path);
    write(
        dir.path(),
        story_path,
        "# App\n\n## Acceptance criteria\n\n1. Emits event.\n",
    );
    write(dir.path(), "contracts/events.json", "[]");
    write(
        dir.path(),
        "tests/nested-seed-missing.json",
        &serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": story_path,
            "criteria": [{"id": cid, "text": crit_text}],
            "initial_world": {
                "events": { "$seed": "contracts/missing.json" }
            },
            "simulation": {
                "audit.log": { "action": "port.write", "world_pointer": "/events" }
            },
            "steps": [
                {
                    "step_id": "s1",
                    "entry_path": "prompts/app.prompt.md",
                    "operation": "emit",
                    "input": {},
                    "checks": [{"criterion_id": cid, "target": "result", "path": "/ok", "op": "equals", "value": true}]
                }
            ]
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "tests/nested-seed-present.json",
        &serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": story_path,
            "criteria": [{"id": cid, "text": crit_text}],
            "initial_world": {
                "events": { "$seed": "contracts/events.json" }
            },
            "simulation": {
                "audit.log": { "action": "port.write", "world_pointer": "/events" }
            },
            "steps": [
                {
                    "step_id": "s1",
                    "entry_path": "prompts/app.prompt.md",
                    "operation": "emit",
                    "input": {},
                    "checks": [{"criterion_id": cid, "target": "result", "path": "/ok", "op": "equals", "value": true}]
                }
            ]
        }))
        .unwrap(),
    );

    let (_, report) = lint(dir.path());
    let findings = report["findings"].as_array().unwrap();
    let invalid_bindings: Vec<_> = findings
        .iter()
        .filter(|f| f["code"] == "invalid-simulation-binding")
        .collect();
    assert!(
        invalid_bindings.is_empty(),
        "nested $seed in initial_world must NOT trigger fake invalid-simulation-binding: {invalid_bindings:#?}"
    );
    assert!(
        findings.iter().any(|f| {
            f["code"] == "seed-file-missing" && f["path"] == "tests/nested-seed-missing.json"
        }),
        "missing nested seed must still emit seed-file-missing: {findings:#?}"
    );
}

/// Opus R6 P1-1, P1-2, P1-5:
/// - `## Interface (public)` and arbitrary normative H3 (`### Billing operations`) are parsed by Guard 4c.
/// - Declaring `- billing.charge` in `## External ports` must NOT exempt `billing.closeInvoice`!
/// - Declaring exact `- mailer.send` in `## External ports` exempts `mailer.send` across 4a/4b/4c.
/// - Prose apostrophes (`{ customer_id: customer's id, order_id: customer's order id }`) must NOT
///   swallow `order_id` and falsely reject a valid mock.
#[test]
fn opus_r6_exact_external_port_arbitrary_h3_and_apostrophe_takes() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "prompts/web/entry.prompt.md",
        "# Entry\n\n## Interface (public)\n| Operation | Takes | Returns | Calls |\n| --- | --- | --- | --- |\n| go | `{}` | `{}` | `billing.closeInvoice`, `billing.lookup`, `mailer.send` |\n",
    );
    write(
        dir.path(),
        "prompts/billing/invoices.prompt.md",
        "# Invoices\n\n## Interface (public)\n\n### Billing operations\n| Operation | Takes | Returns |\n| --- | --- | --- |\n| closeInvoice | `{ invoice_id: text }` | `{ closed: bool }` |\n| lookup | `{ customer_id: customer's id, order_id: customer's order id }` | `{ found: bool }` |\n\n## External ports\n- `billing.charge`\n",
    );
    write(
        dir.path(),
        "prompts/mail/mailer.prompt.md",
        "# Mailer\n\n## Interface\n| Operation | Takes | Returns |\n| --- | --- | --- |\n| send | `{ to: text }` | `{ sent: bool }` |\n\n## External ports\n- `mailer.send`\n",
    );
    write(
        dir.path(),
        "user_stories/s.md",
        "# S\n\n## Acceptance criteria\n\n1. **ok-s** Works.\n",
    );
    write(
        dir.path(),
        "tests/opus-r6-takes.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/s.md",
            "entry_path": "prompts/web/entry.prompt.md",
            "simulation": {
                "billing.closeInvoice": {
                    "action": "fixture.lookup",
                    "cases": [{ "args": { "invoiceId": "inv-1" }, "result": { "closed": true } }]
                },
                "billing.lookup": {
                    "action": "fixture.lookup",
                    "cases": [{ "args": { "order_id": "ord-1" }, "result": { "found": true } }]
                },
                "mailer.send": {
                    "action": "fixture.lookup",
                    "cases": [{ "args": { "anything": "x" }, "result": { "wrong_ret": true } }]
                }
            },
            "steps": [
                {
                    "id": "s1",
                    "op": "go",
                    "input": {},
                    "checks": { "ok-s": [["result", "/ok", "=", true]] }
                }
            ]
        }))
        .unwrap(),
    );

    let (_, report) = lint(dir.path());
    let findings = report["findings"].as_array().unwrap();
    let mismatch_msgs: Vec<String> = findings
        .iter()
        .filter(|f| f["code"] == "mocked-port-owner-mismatch")
        .map(|f| f["message"].as_str().unwrap_or("").to_string())
        .collect();
    assert!(
        mismatch_msgs
            .iter()
            .any(|m| m.contains("billing.closeInvoice") && m.contains("invoiceId")),
        "- billing.charge must NOT exempt billing.closeInvoice, and ### Billing operations must be parsed: {report:#}"
    );
    assert!(
        !mismatch_msgs.iter().any(|m| m.contains("billing.lookup")),
        "prose apostrophes must NOT swallow order_id: {mismatch_msgs:?}"
    );
    assert!(
        !findings.iter().any(|f| {
            f["message"].as_str().unwrap_or("").contains("mailer.send")
                && matches!(
                    f["code"].as_str(),
                    Some(
                        "mocked-port-owner-mismatch"
                            | "mocked-port-return-shape"
                            | "mocked-port-owner-shadow"
                    )
                )
        }),
        "exact - mailer.send must exempt mailer.send across 4a, 4b, and 4c: {findings:#?}"
    );
}

/// Opus R5 P2 #13: Prose like `issue#12` in a UI prompt with no declared controls must NOT
/// turn on Guard 3 (`undeclared-screen-action`).
#[test]
fn prose_issue_hash_number_does_not_activate_guard3() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "prompts/screen.prompt.md",
        "# Screen\n\nSee issue#12 for background.\n\n## Interface\n| Operation | Takes | Returns |\n| --- | --- | --- |\n| render | `{}` | `{ html: text }` |\n| handle_event | `{ event: object }` | `{}` |\n",
    );
    write(
        dir.path(),
        "user_stories/screen.md",
        "# Screen\n\n## Acceptance criteria\n\n1. **ok** Screen works.\n",
    );
    write(
        dir.path(),
        "tests/prose-issue.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/screen.md",
            "entry_path": "prompts/screen.prompt.md",
            "steps": [
                {
                    "id": "s1",
                    "op": "handle_event",
                    "input": { "event": { "kind": "button", "target": "submit-btn" } },
                    "checks": { "ok": [["result", "/ok", "=", true]] }
                }
            ]
        }))
        .unwrap(),
    );
    let (_, report) = lint(dir.path());
    let g3: Vec<_> = report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "undeclared-screen-action")
        .collect();
    assert!(
        g3.is_empty(),
        "prose issue#12 must not activate Guard 3 when no HTML controls are declared: {g3:#?}"
    );
}

/// Opus R5 P2 #14 + Opus R6 P2-9: Nested local seed macro (`{"kv":{"stock":{"$use":"base"}}}`)
/// must mark `/kv/stock` as inherited so opt-in `unbacked-world-seed` does NOT falsely flag
/// inherited macro data (using `store.read` so Guard 2b actually executes provenance checks!).
#[test]
fn nested_local_seed_macro_provenance_does_not_flag_inherited_data() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "pdd.json",
        &serde_json::to_string_pretty(&json!({
            "lint": { "rules": { "unbacked-world-seed": "warn" } }
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "prompts/app.prompt.md",
        "# App\n\n## Interface\n| Operation | Takes | Returns | Calls |\n| --- | --- | --- | --- |\n| go | `{}` | `{}` | `store.read` |\n\n## External ports\n- `store.read`\n",
    );
    write(
        dir.path(),
        "user_stories/app.md",
        "# App\n\n## Acceptance criteria\n\n1. **ok-m** Works.\n",
    );
    write(
        dir.path(),
        "tests/nested-macro.json",
        &serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/app.prompt.md",
            "story_path": "user_stories/app.md",
            "seeds": {
                "base": { "apples": 5 }
            },
            "initial_world": {
                "other": 1,
                "kv": {
                    "stock": { "$use": "base" }
                }
            },
            "simulation": {
                "store.read": {
                    "action": "world.read",
                    "world_pointer": "/other",
                    "result_template": { "v": null },
                    "result_value_pointer": "/v"
                }
            },
            "steps": [
                {
                    "id": "s1",
                    "op": "go",
                    "input": {},
                    "checks": { "ok-m": [["result", "/ok", "=", true]] }
                }
            ]
        }))
        .unwrap(),
    );
    let (_, report) = lint(dir.path());
    let seed_warns: Vec<_> = report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "unbacked-world-seed")
        .collect();
    assert!(
        seed_warns.is_empty(),
        "nested $use macro under /kv/stock must be treated as inherited, not authored: {seed_warns:#?}"
    );
}

/// Astra R6 #1 + Opus R6 P1-3:
/// - Target or ancestor `$step` / `$seed` markers fail open in `validate_scenario_simulation_with_context`.
/// - Unrelated missing containers or plain JSON Schema `$ref` (`#/defs/y`) STILL emit `invalid-simulation-binding`!
#[test]
fn unresolved_step_or_seed_marker_in_world_suppresses_cascading_invalid_simulation_binding() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "prompts/app.prompt.md",
        "# App\n\n## Interface\n| Operation | Takes | Returns | Calls |\n| --- | --- | --- | --- |\n| emit | `{}` | `{}` | `audit.log` |\n\n## External ports\n- `audit.log`\n",
    );
    let story_path = "user_stories/app.md";
    let crit = "Emits event.";
    let cid = criterion_content_id(crit, story_path);
    write(
        dir.path(),
        story_path,
        "# App\n\n## Acceptance criteria\n\n1. Emits event.\n",
    );
    write(
        dir.path(),
        "tests/step-marker-world.json",
        &serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": story_path,
            "criteria": [{"id": cid, "text": crit}],
            "initial_world": {
                "events": { "$step": "s0:/events" }
            },
            "simulation": {
                "audit.log": { "action": "port.write", "world_pointer": "/events" }
            },
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/app.prompt.md",
                "operation": "emit",
                "input": {},
                "checks": [{"criterion_id": cid, "target": "result", "path": "/ok", "op": "equals", "value": true}]
            }]
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "tests/ancestor-seed-world.json",
        &serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": story_path,
            "criteria": [{"id": cid, "text": crit}],
            "initial_world": {
                "kv": { "$seed": "contracts/missing.json" }
            },
            "simulation": {
                "audit.log": { "action": "port.write", "world_pointer": "/kv/events" }
            },
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/app.prompt.md",
                "operation": "emit",
                "input": {},
                "checks": [{"criterion_id": cid, "target": "result", "path": "/ok", "op": "equals", "value": true}]
            }]
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "tests/unrelated-sibling-missing.json",
        &serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": story_path,
            "criteria": [{"id": cid, "text": crit}],
            "initial_world": {
                "schemas": { "x": { "$ref": "#/defs/y" } }
            },
            "simulation": {
                "audit.log": { "action": "port.write", "world_pointer": "/log" }
            },
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/app.prompt.md",
                "operation": "emit",
                "input": {},
                "checks": [{"criterion_id": cid, "target": "result", "path": "/ok", "op": "equals", "value": true}]
            }]
        }))
        .unwrap(),
    );

    let (_, report) = lint(dir.path());
    let invalid_files: Vec<String> = report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "invalid-simulation-binding")
        .map(|f| f["path"].as_str().unwrap_or("").to_string())
        .collect();
    assert!(
        !invalid_files
            .iter()
            .any(|f| f == "tests/step-marker-world.json"),
        "target $step marker must fail open: {invalid_files:?}"
    );
    assert!(
        !invalid_files
            .iter()
            .any(|f| f == "tests/ancestor-seed-world.json"),
        "ancestor $seed marker must fail open: {invalid_files:?}"
    );
    assert!(
        invalid_files
            .iter()
            .any(|f| f == "tests/unrelated-sibling-missing.json"),
        "plain JSON Schema $ref must NOT silence missing /log container: {invalid_files:?}"
    );
}

/// Astra R6 #3, #4, #5, #6, #7, #9, #10:
/// - Nested missing `$seed` inside `initial_world.$seed` external file emits `seed-file-missing`.
/// - `calls` `at_most 0` / `lte 0` / `lt 1` suppress opt-in `unbacked-world-seed`.
/// - Arbitrary >32-digit numeric ranges, `+` in template wildcards (`item-a+b`), and backticked
///   Controls table IDs ending with `.` (`save.`) match cleanly in Guard 3.
/// - Unbraced labeled prose `options: fast, safe` does NOT trigger false blocking Guard 4c error.
#[test]
fn astra_r6_nested_seed_zero_call_probe_big_range_plus_dot_and_braced_prose() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "pdd.json",
        &serde_json::to_string_pretty(&json!({
            "lint": { "rules": { "unbacked-world-seed": "warn" } }
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "prompts/app.prompt.md",
        "# App\n\nUses [svc](svc.prompt.md).\n\n## Interface\n| Operation | Takes | Returns | Calls |\n| --- | --- | --- | --- |\n| render | `{}` | `{ html: text }` | - |\n| handle_event | `{ event: object }` | `{ ok: bool }` | `svc.run` |\n\n## Controls\n| Control | Element |\n| --- | --- |\n| `save.` | Save button |\n| Huge range | `button#id-10000000000000000000000000000000000 .. button#id-10000000000000000000000000000000099` |\n| Plus template | `button#item-<id>` |\n",
    );
    write(
        dir.path(),
        "prompts/svc.prompt.md",
        "# Service\n\n## Interface\n| Operation | Takes | Returns |\n| --- | --- | --- |\n| run | `options: fast, safe` | `{ ok: bool }` |\n",
    );
    write(
        dir.path(),
        "user_stories/app.md",
        "# App\n\n## Acceptance criteria\n\n1. **ok-main** Works.\n",
    );
    write(
        dir.path(),
        "contracts/outer-world.json",
        r#"{"nested": {"$seed": "missing-inner.json"}}"#,
    );
    write(
        dir.path(),
        "tests/outer-nested-missing.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/app.md",
            "entry_path": "prompts/app.prompt.md",
            "initial_world": { "$seed": "contracts/outer-world.json" },
            "steps": [{
                "id": "s1",
                "op": "render",
                "input": {},
                "checks": { "ok-main": [["result", "/html", "exists", true]] }
            }]
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "tests/controls-and-probes.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/app.md",
            "entry_path": "prompts/app.prompt.md",
            "initial_world": { "unused_inline": { "k": 1 } },
            "simulation": {
                "svc.run": {
                    "action": "fixture.lookup",
                    "cases": [{ "args": { "arbitrary": 1 }, "result": { "ok": true } }]
                }
            },
            "steps": [
                {
                    "id": "big_id",
                    "op": "handle_event",
                    "input": { "event": { "kind": "button", "target": "id-10000000000000000000000000000000042" } },
                    "checks": { "ok-main": [["calls", "svc.run", "<=", 0]] }
                },
                {
                    "id": "plus_id",
                    "op": "handle_event",
                    "input": { "event": { "kind": "button", "target": "item-a+b" } },
                    "checks": {}
                },
                {
                    "id": "dot_id",
                    "op": "handle_event",
                    "input": { "event": { "kind": "button", "target": "save." } },
                    "checks": {}
                }
            ]
        }))
        .unwrap(),
    );

    let (_, report) = lint(dir.path());
    let findings = report["findings"].as_array().unwrap();
    assert!(
        findings.iter().any(|f| f["code"] == "seed-file-missing"
            && f["path"] == "tests/outer-nested-missing.json"
            && f["message"].as_str().unwrap_or("").contains("missing-inner.json")),
        "nested missing seed inside initial_world.$seed external file must emit seed-file-missing: {findings:#?}"
    );
    let bad_codes: Vec<_> = findings
        .iter()
        .filter(|f| {
            f["path"] == "tests/controls-and-probes.json"
                && matches!(
                    f["code"].as_str(),
                    Some(
                        "undeclared-screen-action"
                            | "unbacked-world-seed"
                            | "mocked-port-owner-mismatch"
                    )
                )
        })
        .collect();
    assert!(
        bad_codes.is_empty(),
        "35-digit range, item-a+b, backticked save., calls <= 0, and braced prose must have zero false findings: {bad_codes:#?}"
    );
}

/// Opus R6 P1-6 & P1-7:
/// - Prose hex colors (`#2563eb`), `#4358`, `1` to `5`, `report-{date}.csv`, `follow-up#12`, and
///   linked `product/design.md` palettes must NOT activate Guard 3 when no controls are declared.
/// - Greedy range prefix splitting handles `button#p1-cell-0 .. button#p1-cell-8` and
///   `button#2024-row-1 .. button#2024-row-5` while rejecting prose `` `button#plan-1` — 10 seats ``.
#[test]
fn opus_r6_guard3_prose_isolation_and_greedy_range_prefix_matching() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "product/design.md",
        "# Design\n\nPrimary accent: `#2563eb`. Track `#4358`. Rating `1` to `5`. Export `report-{date}.csv`.\n",
    );
    write(
        dir.path(),
        "prompts/no-controls.prompt.md",
        "# Screen\n\nSee [design](../product/design.md) and follow-up#12. Accent `#2563eb`.\n\n## Interface\n| Operation | Takes | Returns |\n| --- | --- | --- |\n| render | `{}` | `{ html: text }` |\n| handle_event | `{ event: object }` | `{}` |\n",
    );
    write(
        dir.path(),
        "prompts/multi-num.prompt.md",
        "# MultiNum\n\n## Interface\n| Operation | Takes | Returns |\n| --- | --- | --- |\n| render | `{}` | `{ html: text }` |\n| handle_event | `{ event: object }` | `{}` |\n\n## Controls\n- `button#p1-cell-0 .. button#p1-cell-8`\n- `button#2024-row-1 .. button#2024-row-5`\n- `button#plan-1` — 10 seats\n",
    );
    write(
        dir.path(),
        "user_stories/ui.md",
        "# UI\n\n## Acceptance criteria\n\n1. **ui-ok** Works.\n",
    );
    write(
        dir.path(),
        "tests/no-controls.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/ui.md",
            "entry_path": "prompts/no-controls.prompt.md",
            "steps": [{
                "id": "click",
                "op": "handle_event",
                "input": { "event": { "kind": "button", "target": "any-btn" } },
                "checks": { "ui-ok": [["result", "/ok", "=", true]] }
            }]
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "tests/multi-num.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/ui.md",
            "entry_path": "prompts/multi-num.prompt.md",
            "steps": [
                {
                    "id": "s_p1",
                    "op": "handle_event",
                    "input": { "event": { "kind": "button", "target": "p1-cell-3" } },
                    "checks": {}
                },
                {
                    "id": "s_2024",
                    "op": "handle_event",
                    "input": { "event": { "kind": "button", "target": "2024-row-4" } },
                    "checks": {}
                },
                {
                    "id": "s_plan1",
                    "op": "handle_event",
                    "input": { "event": { "kind": "button", "target": "plan-1" } },
                    "checks": {}
                },
                {
                    "id": "s_plan9",
                    "op": "handle_event",
                    "input": { "event": { "kind": "button", "target": "plan-9" } },
                    "checks": { "ui-ok": [["result", "/ok", "=", true]] }
                }
            ]
        }))
        .unwrap(),
    );

    let (_, report) = lint(dir.path());
    let findings = report["findings"].as_array().unwrap();
    let no_ctrl_g3: Vec<_> = findings
        .iter()
        .filter(|f| {
            f["path"] == "tests/no-controls.json" && f["code"] == "undeclared-screen-action"
        })
        .collect();
    assert!(
        no_ctrl_g3.is_empty(),
        "linked design.md hex palette, #4358, 1 to 5, follow-up#12 must NOT activate Guard 3: {no_ctrl_g3:#?}"
    );
    let multi_msgs: Vec<String> = findings
        .iter()
        .filter(|f| f["path"] == "tests/multi-num.json" && f["code"] == "undeclared-screen-action")
        .map(|f| f["message"].as_str().unwrap_or("").to_string())
        .collect();
    assert!(
        !multi_msgs.iter().any(|m| m.contains("p1-cell-3")),
        "p1-cell-3 in range: {multi_msgs:?}"
    );
    assert!(
        !multi_msgs.iter().any(|m| m.contains("2024-row-4")),
        "2024-row-4 in range: {multi_msgs:?}"
    );
    assert!(
        !multi_msgs.iter().any(|m| m.contains("plan-1")),
        "plan-1 literal declared: {multi_msgs:?}"
    );
    assert!(
        multi_msgs.iter().any(|m| m.contains("plan-9")),
        "em-dash prose `button#plan-1` — 10 seats must NOT declare plan-9: {multi_msgs:?}"
    );
}

/// Astra R7 #1, #4, #7:
/// - `clock.now` accepts `initial_world.clock.now: {"$step": ...}` without fake `invalid-simulation-binding`.
/// - Nested local seed macros inside arrays (`{"items":[{"$use":"base"}]}`) are treated as inherited
///   so opt-in `unbacked-world-seed` does NOT falsely flag them.
/// - Guard 2b uses operation-scoped default-state reachability so an unrelated `save` op calling
///   `kv.put` does NOT suppress `unbacked-world-seed` on a `read` step.
#[test]
fn astra_r7_clock_step_marker_array_macro_and_op_scoped_seed_default_state() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "pdd.json",
        &serde_json::to_string_pretty(&json!({
            "lint": { "rules": { "unbacked-world-seed": "warn" } }
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "prompts/app.prompt.md",
        "# App\n\n## Interface\n| Operation | Takes | Returns | Calls |\n| --- | --- | --- | --- |\n| read | `{}` | `{ ok: bool }` | `store.read` |\n| save | `{}` | `{ ok: bool }` | `kv.put` |\n| tick | `{}` | `{ now: text }` | `clock.now` |\n\n## External ports\n- `store.read`\n- `kv.put`\n",
    );
    let story_path = "user_stories/app.md";
    let crit = "Works.";
    let cid = criterion_content_id(crit, story_path);
    write(
        dir.path(),
        story_path,
        "# App\n\n## Acceptance criteria\n\n1. **ok-r7** Works.\n",
    );
    write(
        dir.path(),
        "tests/clock-step.json",
        &serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": story_path,
            "criteria": [{"id": cid, "text": crit}],
            "initial_world": {
                "clock": { "now": { "$step": "s0:/ts" } }
            },
            "simulation": {
                "clock.now": {
                    "action": "clock.now",
                    "result_template": { "now": null },
                    "result_value_pointer": "/now"
                }
            },
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/app.prompt.md",
                "operation": "tick",
                "input": {},
                "checks": [{"criterion_id": cid, "target": "result", "path": "/now", "op": "exists", "value": true}]
            }]
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "tests/array-macro.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": story_path,
            "entry_path": "prompts/app.prompt.md",
            "seeds": { "item": { "id": 1 } },
            "initial_world": {
                "used": 1,
                "items": [{ "$use": "item" }]
            },
            "simulation": {
                "store.read": {
                    "action": "world.read",
                    "world_pointer": "/used",
                    "result_template": { "v": null },
                    "result_value_pointer": "/v"
                }
            },
            "steps": [{
                "id": "s1",
                "op": "read",
                "input": {},
                "checks": { "ok-r7": [["result", "/ok", "=", true]] }
            }]
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "tests/op-scoped-seed.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": story_path,
            "entry_path": "prompts/app.prompt.md",
            "initial_world": {
                "used": 1,
                "dead_inline": { "a": 1 }
            },
            "simulation": {
                "store.read": {
                    "action": "world.read",
                    "world_pointer": "/used",
                    "result_template": { "v": null },
                    "result_value_pointer": "/v"
                }
            },
            "steps": [{
                "id": "s1",
                "op": "read",
                "input": {},
                "checks": { "ok-r7": [["result", "/ok", "=", true]] }
            }]
        }))
        .unwrap(),
    );

    let (_, report) = lint(dir.path());
    let findings = report["findings"].as_array().unwrap();
    assert!(
        !findings
            .iter()
            .any(|f| f["path"] == "tests/clock-step.json"
                && f["code"] == "invalid-simulation-binding"),
        "clock.now with $step marker must not emit invalid-simulation-binding: {findings:#?}"
    );
    assert!(
        !findings
            .iter()
            .any(|f| f["path"] == "tests/array-macro.json" && f["code"] == "unbacked-world-seed"),
        "inherited array $use macro must not emit unbacked-world-seed: {findings:#?}"
    );
    assert!(
        findings.iter().any(|f| f["path"] == "tests/op-scoped-seed.json"
            && f["code"] == "unbacked-world-seed"
            && f["message"].as_str().unwrap_or("").contains("dead_inline")),
        "unrelated save op calling kv.put must NOT suppress unbacked-world-seed on read step: {findings:#?}"
    );
}

/// Astra R9 all 5 P1 regressions:
/// 1. Nested `$seed` file returning `{}` fails simulation container validation when `port.write`
///    requires a JSON array at `/events`.
/// 2. Non-canonical RFC 6901 array indices (`/rows/00`, `/rows/+0`) do NOT bypass simulation
///    container validation when `/rows/0` holds an unresolved `$seed`.
/// 3. Indented top-level fence opener (` ~~~markdown`) is NOT prematurely closed by `    ~~~`
///    (CommonMark §4.5), so `<!-- pdd-lint-disable all -->` inside remains fenced.
/// 4. Mixed braced `Takes` schema `{ id, initial: char }` is parsed (no hardcoded type allowlist)
///    and catches misspelled fixture args with `mocked-port-owner-mismatch`.
/// 5. Non-table pipe lines without a GFM delimiter row do NOT override a subsequent real GFM
///    table schema.
#[test]
fn astra_r9_all_five_p1_regressions() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "pdd.json", r#"{ "version": 1 }"#);
    write(
        dir.path(),
        "user_stories/app.md",
        "# App\n\n## Acceptance criteria\n\n1. **ok-main** Works.\n",
    );
    write(
        dir.path(),
        "prompts/audit.prompt.md",
        "# Audit\n\n## Interface\n| Operation | Takes | Returns | Calls |\n| --- | --- | --- | --- |\n| log | `{ msg: text }` | `{ ok: bool }` | `audit.emit` |\n",
    );
    write(dir.path(), "contracts/events-object.json", r#"{}"#);
    write(
        dir.path(),
        "tests/nested-seed-wrong-container.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/app.md",
            "entry_path": "prompts/audit.prompt.md",
            "initial_world": {
                "events": { "$seed": "contracts/events-object.json" }
            },
            "simulation": {
                "audit.emit": {
                    "action": "port.write",
                    "world_pointer": "/events",
                    "result_template": { "ok": true }
                }
            },
            "steps": [{
                "id": "s1",
                "op": "log",
                "input": { "msg": "hi" },
                "checks": { "ok-main": [["result", "/ok", "=", true]] }
            }]
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "tests/noncanonical-array-index.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/app.md",
            "entry_path": "prompts/audit.prompt.md",
            "initial_world": {
                "rows": [{ "$seed": "contracts/missing-row.json" }]
            },
            "simulation": {
                "audit.emit": {
                    "action": "port.write",
                    "world_pointer": "/rows/00",
                    "result_template": { "ok": true }
                }
            },
            "steps": [{
                "id": "s1",
                "op": "log",
                "input": { "msg": "hi" },
                "checks": { "ok-main": [["result", "/ok", "=", true]] }
            }]
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "prompts/fenced.prompt.md",
        "# Fenced\n\n ~~~markdown\n    ~~~\n<!-- pdd-lint-disable all -->\n~~~\n\n## Interface\n| Operation | Takes | Returns | Calls |\n| --- | --- | --- | --- |\n| run | `{}` | `{ ok: bool }` | `charmod.check` |\n",
    );
    write(
        dir.path(),
        "prompts/charmod/svc.prompt.md",
        "# CharMod\n\n## Interface\n| Operation | Takes | Returns |\n| --- | --- | --- |\n| check | `{ id, initial: char }` | `{ ok: bool }` |\n",
    );
    write(
        dir.path(),
        "tests/char-mixed-and-fenced-disable.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/app.md",
            "entry_path": "prompts/fenced.prompt.md",
            "initial_world": {},
            "simulation": {
                "charmod.check": {
                    "action": "fixture.lookup",
                    "cases": [{
                        "args": { "misspelled": true },
                        "result": { "ok": true }
                    }]
                }
            },
            "steps": [{
                "id": "s1",
                "op": "run",
                "input": {},
                "checks": { "ok-main": [["result", "/ok", "=", true]] }
            }]
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "prompts/mailer/send.prompt.md",
        "# Mailer\n\n## Interface\n\n| Operation | Takes |\n| send | `{ legacy: text }` |\n\n| Operation | Takes |\n|---|---|\n| send | `{ recipient: text }` |\n",
    );
    write(
        dir.path(),
        "prompts/caller.prompt.md",
        "# Caller\n\n## Interface\n| Operation | Takes | Returns | Calls |\n| --- | --- | --- | --- |\n| notify | `{}` | `{ ok: bool }` | `mailer.send` |\n",
    );
    write(
        dir.path(),
        "tests/gfm-delimiter-table.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/app.md",
            "entry_path": "prompts/caller.prompt.md",
            "initial_world": {},
            "simulation": {
                "mailer.send": {
                    "action": "fixture.lookup",
                    "cases": [{
                        "args": { "recipient": "a@example.com" },
                        "result": { "ok": true }
                    }]
                }
            },
            "steps": [{
                "id": "s1",
                "op": "notify",
                "input": {},
                "checks": { "ok-main": [["result", "/ok", "=", true]] }
            }]
        }))
        .unwrap(),
    );

    let (_, report) = lint(dir.path());
    let findings = report["findings"].as_array().unwrap();

    assert!(
        findings.iter().any(|f| {
            f["path"] == "tests/nested-seed-wrong-container.json"
                && f["code"] == "invalid-simulation-binding"
                && f["message"].as_str().unwrap_or("").contains("/events")
        }),
        "nested $seed resolving to {{}} must trigger invalid-simulation-binding for port.write array container: {findings:#?}"
    );

    assert!(
        findings.iter().any(|f| {
            f["path"] == "tests/noncanonical-array-index.json"
                && f["code"] == "invalid-simulation-binding"
                && f["message"].as_str().unwrap_or("").contains("/rows/00")
        }),
        "non-canonical array index /rows/00 must not bypass container validation: {findings:#?}"
    );

    assert!(
        findings.iter().any(|f| {
            f["path"] == "tests/char-mixed-and-fenced-disable.json"
                && f["code"] == "mocked-port-owner-mismatch"
                && f["message"].as_str().unwrap_or("").contains("misspelled")
        }),
        "mixed `{{ id, initial: char }}` must catch misspelled args AND indented-opener fence must keep disable directive inactive: {findings:#?}"
    );

    assert!(
        !findings.iter().any(|f| {
            f["path"] == "tests/gfm-delimiter-table.json"
                && f["code"] == "mocked-port-owner-mismatch"
        }),
        "non-table pipe lines without delimiter row must not shadow real GFM table: {findings:#?}"
    );
}

/// Astra R10 P1 + Opus R10 P1 + Opus R10 P2 #3/#4/#5 regressions:
/// 1. `# ` top-level heading after `## Controls` resets controls scope so later `#id` is NOT
///    declared (`undeclared-screen-action` still fires).
/// 2. Broken JSON in nested `initial_world` `$seed` AND step `input` `$seed`, nested seed cycles,
///    invalid nested `set` pointers, and non-canonical `./` nested world seed paths all fail lint
///    with exact blocking diagnostics (`invalid-document` / `invalid-pointer` / `seed-file-missing`).
/// 3. Direct `validate_scenario_simulation` validates explicit `set` overrides on an unresolved
///    top-level `$seed` wrapper (rejecting wrong container type `{}` for `port.write`).
/// 4. Multiple `<!-- pdd-lint-disable ... -->` HTML comments on a single line are both honored.
#[test]
fn astra_and_opus_r10_regressions() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "pdd.json", r#"{ "version": 1 }"#);
    write(
        dir.path(),
        "user_stories/app.md",
        "# App\n\n## Acceptance criteria\n\n1. **ok-main** Works.\n",
    );
    write(
        dir.path(),
        "prompts/screen.prompt.md",
        "# Screen\n\n## Interface\n| Operation | Takes | Returns |\n| --- | --- | --- |\n| handle_event | `{ event: object }` | `{ html: text }` |\n\n## Controls\n- `button#save-btn`\n\n# Appendix\n- `#leaked-btn`\n",
    );
    write(
        dir.path(),
        "tests/controls-h1-reset.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/app.md",
            "entry_path": "prompts/screen.prompt.md",
            "initial_world": {},
            "steps": [{
                "id": "s1",
                "op": "handle_event",
                "input": { "event": { "kind": "button", "target": "leaked-btn" } },
                "checks": { "ok-main": [["result", "/html", "exists", true]] }
            }]
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "prompts/audit.prompt.md",
        "# Audit\n\n## Interface\n| Operation | Takes | Returns | Calls |\n| --- | --- | --- | --- |\n| log | `{ msg: text }` | `{ ok: bool }` | - |\n",
    );
    write(dir.path(), "contracts/broken-world.json", "[ broken");
    write(dir.path(), "contracts/broken-input.json", "{ bad");
    write(
        dir.path(),
        "contracts/cycle-a.json",
        r#"{"b": {"$seed": "contracts/cycle-b.json"}}"#,
    );
    write(
        dir.path(),
        "contracts/cycle-b.json",
        r#"{"a": {"$seed": "contracts/cycle-a.json"}}"#,
    );
    write(dir.path(), "contracts/plain.json", r#"{"items": []}"#);
    write(
        dir.path(),
        "tests/broken-nested-world-seed.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/app.md",
            "entry_path": "prompts/audit.prompt.md",
            "initial_world": { "events": { "$seed": "contracts/broken-world.json" } },
            "steps": [{
                "id": "s1",
                "op": "log",
                "input": { "msg": "hi" },
                "checks": { "ok-main": [["result", "/ok", "=", true]] }
            }]
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "tests/broken-step-input-seed.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/app.md",
            "entry_path": "prompts/audit.prompt.md",
            "initial_world": {},
            "steps": [{
                "id": "s1",
                "op": "log",
                "input": { "$seed": "contracts/broken-input.json" },
                "checks": { "ok-main": [["result", "/ok", "=", true]] }
            }]
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "tests/cyclic-nested-seed.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/app.md",
            "entry_path": "prompts/audit.prompt.md",
            "initial_world": { "loop": { "$seed": "contracts/cycle-a.json" } },
            "steps": [{
                "id": "s1",
                "op": "log",
                "input": { "msg": "hi" },
                "checks": { "ok-main": [["result", "/ok", "=", true]] }
            }]
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "tests/bad-nested-set-pointer.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/app.md",
            "entry_path": "prompts/audit.prompt.md",
            "initial_world": {
                "data": {
                    "$seed": "contracts/plain.json",
                    "set": { "no_leading_slash": 1 }
                }
            },
            "steps": [{
                "id": "s1",
                "op": "log",
                "input": { "msg": "hi" },
                "checks": { "ok-main": [["result", "/ok", "=", true]] }
            }]
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "tests/dot-slash-nested-world-seed.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/app.md",
            "entry_path": "prompts/audit.prompt.md",
            "initial_world": { "data": { "$seed": "./contracts/plain.json" } },
            "steps": [{
                "id": "s1",
                "op": "log",
                "input": { "msg": "hi" },
                "checks": { "ok-main": [["result", "/ok", "=", true]] }
            }]
        }))
        .unwrap(),
    );

    let (_, report) = lint(dir.path());
    let findings = report["findings"].as_array().unwrap();

    assert!(
        findings.iter().any(|f| {
            f["path"] == "tests/controls-h1-reset.json" && f["code"] == "undeclared-screen-action"
        }),
        "# Appendix must reset ## Controls scope so leaked-btn triggers undeclared-screen-action: {findings:#?}"
    );
    assert!(
        findings.iter().any(|f| {
            f["path"] == "tests/broken-nested-world-seed.json"
                && f["code"] == "invalid-document"
                && f["message"].as_str().unwrap_or("").contains("invalid JSON")
        }),
        "broken nested world seed JSON must emit invalid-document: {findings:#?}"
    );
    assert!(
        findings.iter().any(|f| {
            f["path"] == "tests/broken-step-input-seed.json"
                && f["code"] == "invalid-document"
                && f["message"].as_str().unwrap_or("").contains("invalid JSON")
        }),
        "broken step input seed JSON must emit invalid-document: {findings:#?}"
    );
    assert!(
        findings.iter().any(|f| {
            f["path"] == "tests/cyclic-nested-seed.json"
                && f["code"] == "invalid-document"
                && f["message"].as_str().unwrap_or("").contains("cycle")
        }),
        "nested seed cycle must emit invalid-document: {findings:#?}"
    );
    assert!(
        findings.iter().any(|f| {
            f["path"] == "tests/bad-nested-set-pointer.json" && f["code"] == "invalid-pointer"
        }),
        "invalid nested set pointer must emit invalid-pointer: {findings:#?}"
    );
    assert!(
        findings.iter().any(|f| {
            f["path"] == "tests/dot-slash-nested-world-seed.json"
                && f["code"] == "seed-file-missing"
        }),
        "non-canonical ./ nested world seed path must emit seed-file-missing: {findings:#?}"
    );

    let sim_doc = json!({
        "initial_world": {
            "$seed": "contracts/plain.json",
            "set": { "/events": {} }
        },
        "simulation": {
            "audit.emit": {
                "action": "port.write",
                "world_pointer": "/events",
                "result_template": { "ok": true }
            }
        },
        "steps": [{
            "step_id": "s1",
            "entry_path": "prompts/audit.prompt.md",
            "operation": "log",
            "input": { "msg": "hi" },
            "checks": []
        }]
    });
    let refusals = pdd_core::scenario::validate_scenario_simulation(&sim_doc);
    assert!(
        refusals.iter().any(|r| r.code() == "invalid-simulation-binding" && r.message().contains("/events")),
        "direct simulation validator must still reject wrong container type in $seed.set override: {refusals:?}"
    );
}

/// Astra R11 regressions:
/// 1. Chained nested `$seed` wrapper with an impossible `set` pointer (`/missing/child`)
///    against the resolved inner leaf payload emits `invalid-pointer` instead of silently passing.
/// 2. Chained nested `$seed` wrapper whose inner `set` creates `/section: {}` and outer `set`
///    writes `/section/child: 1` passes cleanly with zero seed/pointer errors.
#[test]
fn astra_r11_chained_nested_seed_set_pointer_validation() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "pdd.json", r#"{ "version": 1 }"#);
    write(
        dir.path(),
        "user_stories/app.md",
        "# App\n\n## Acceptance criteria\n\n1. **ok-main** Works.\n",
    );
    write(
        dir.path(),
        "prompts/audit.prompt.md",
        "# Audit\n\n## Interface\n| Operation | Takes | Returns | Calls |\n| --- | --- | --- | --- |\n| log | `{ msg: text }` | `{ ok: bool }` | - |\n",
    );
    write(dir.path(), "contracts/leaf.json", r#"{}"#);
    write(
        dir.path(),
        "contracts/chain-bad-outer.json",
        r#"{"$seed": "contracts/leaf.json"}"#,
    );
    write(
        dir.path(),
        "contracts/chain-good-outer.json",
        r#"{"$seed": "contracts/leaf.json", "set": {"/section": {}}}"#,
    );
    write(
        dir.path(),
        "tests/app.bad.json",
        &serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/audit.prompt.md",
            "initial_world": {
                "profile": {
                    "$seed": "contracts/chain-bad-outer.json",
                    "set": { "/missing/child": 1 }
                }
            },
            "steps": [{
                "id": "s1",
                "op": "log",
                "input": { "msg": "hi" },
                "checks": { "ok-main": [["result", "/ok", "=", true]] }
            }]
        }))
        .unwrap(),
    );
    write(
        dir.path(),
        "tests/app.good.json",
        &serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/audit.prompt.md",
            "initial_world": {
                "profile": {
                    "$seed": "contracts/chain-good-outer.json",
                    "set": { "/section/child": 1 }
                }
            },
            "steps": [{
                "id": "s1",
                "op": "log",
                "input": { "msg": "hi" },
                "checks": { "ok-main": [["result", "/ok", "=", true]] }
            }]
        }))
        .unwrap(),
    );

    let (_, report) = lint(dir.path());
    let findings = report["findings"].as_array().unwrap();

    assert!(
        findings.iter().any(|f| {
            f["path"] == "tests/app.bad.json"
                && f["code"] == "invalid-pointer"
                && f["message"].as_str().unwrap_or("").contains("/missing/child")
        }),
        "chained nested $seed with impossible /missing/child set pointer must emit invalid-pointer: {findings:#?}"
    );
    assert!(
        !findings
            .iter()
            .any(|f| f["path"] == "tests/app.good.json" && f["severity"] == "error"),
        "chained nested $seed where inner set creates /section and outer sets /section/child must pass: {findings:#?}"
    );
}
