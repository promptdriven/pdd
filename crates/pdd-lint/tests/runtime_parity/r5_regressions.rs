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
        "# Service\n\n## Interface\n\n### Types\n| Type | Shape |\n| --- | --- |\n| Thing | `{ id: text }` |\n\n### Operations\n| Operation | Takes | Returns |\n| --- | --- |\n| run | `{ limit: int<10, high: int>0 }` | `{ ok: bool }` |\n| check | `{ user_id: text }` | `{ ok: bool }` |\n\n# Appendix\n\n### Operations\n| Operation | Takes | Returns |\n| --- | --- |\n| ghost | `{ bad: text }` | `{ ok: bool }` |\n",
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
                    "cases": [{ "args": { "limit": 5, "high": 2 }, "reply": { "ok": true } }]
                },
                "svc.check": {
                    "action": "fixture.lookup",
                    "cases": [{ "args": { "wrong_key": "u1" }, "reply": { "ok": true } }]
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

/// Opus R5 P1 #2 (part 2) & P2 #7:
/// - `## Interface (public)` is recognized for Guard 4c Takes parity.
/// - Bare-module external port declaration (`- mailer` in `## External ports`) exempts `mailer.send`.
#[test]
fn interface_parenthetical_heading_and_bare_module_external_port() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "prompts/entry.prompt.md",
        "# Entry\n\nUses [svc](svc.prompt.md) and [mailer](mailer.prompt.md).\n\n## Interface (public)\n| Operation | Takes | Returns | Calls |\n| --- | --- | --- | --- |\n| go | `{}` | `{}` | `svc.run`, `mailer.send` |\n",
    );
    write(
        dir.path(),
        "prompts/svc.prompt.md",
        "# Service\n\n## Interface (public)\n| Operation | Takes | Returns |\n| --- | --- | --- |\n| run | `{ expected_key: text }` | `{ ok: bool }` |\n",
    );
    write(
        dir.path(),
        "prompts/mailer.prompt.md",
        "# Mailer\n\n## Interface\n| Operation | Takes | Returns |\n| --- | --- | --- |\n| send | `{ to: text }` | `{ sent: bool }` |\n\n## External ports\n- `mailer`\n",
    );
    write(
        dir.path(),
        "user_stories/s.md",
        "# S\n\n## Acceptance criteria\n\n1. **ok** Works.\n",
    );
    write(
        dir.path(),
        "tests/parens-and-bare-port.json",
        &serde_json::to_string_pretty(&json!({
            "story_path": "user_stories/s.md",
            "entry_path": "prompts/entry.prompt.md",
            "simulation": {
                "svc.run": {
                    "action": "fixture.lookup",
                    "cases": [{ "args": { "wrong_key": "x" }, "reply": { "ok": true } }]
                },
                "mailer.send": {
                    "action": "fixture.lookup",
                    "cases": [{ "args": { "anything": "x" }, "reply": { "sent": true } }]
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
    let msgs: Vec<String> = report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "mocked-port-owner-mismatch")
        .map(|f| f["message"].as_str().unwrap_or("").to_string())
        .collect();
    assert!(
        msgs.iter()
            .any(|m| m.contains("svc.run") && m.contains("wrong_key")),
        "## Interface (public) must be parsed by Guard 4c: {report:#}"
    );
    assert!(
        !msgs.iter().any(|m| m.contains("mailer.send")),
        "bare module `- mailer` in ## External ports must exempt mailer.send: {report:#}"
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

/// Opus R5 P2 #14: Nested local seed macro (`{"kv":{"stock":{"$use":"base"}}}`) must mark `/kv/stock`
/// as inherited so opt-in `unbacked-world-seed` does NOT falsely flag inherited macro data.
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
        "# App\n\n## Interface\n| Operation | Takes | Returns | Calls |\n| --- | --- | --- | --- |\n| go | `{}` | `{}` | `kv.get` |\n",
    );
    write(
        dir.path(),
        "user_stories/app.md",
        "# App\n\n## Acceptance criteria\n\n1. **ok** Works.\n",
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
                "kv": {
                    "stock": { "$use": "base" }
                }
            },
            "simulation": {
                "kv.get": { "action": "world.read", "world_pointer": "/other" }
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
