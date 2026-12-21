use super::*;

fn setup_vault_repo(s: &Sandbox) {
    s.init("main");
    s.write(
        "prompts/vault.prompt.md",
        "# Vault\n\nReads vault files and refuses path traversal.\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `read_file` | `{ path: text }` | `{ ok: bool }` | `path_traversal` | `vault.write` |\n\n## External ports\n\n- `vault.write`\n\n</details>\n",
    );
    s.write(
        "user_stories/vault.md",
        "# Vault read\n\nAs an operator, I want safe vault reads, so that path traversal is blocked.\n\n## Acceptance criteria\n\n1. **read-file** Reading a normal file succeeds.\n2. **deny-traversal** Reading `../secret` fails with `path_traversal` without writing.\n",
    );
    s.write_json(
        "tests/vault.json",
        &json!({
            "entry_path": "prompts/vault.prompt.md",
            "initial_world": { "events": [] },
            "simulation": { "vault.write": "port.write(/events)" },
            "steps": [
                {
                    "id": "ok-read",
                    "op": "read_file",
                    "input": { "path": "notes.txt" },
                    "checks": { "read-file": [["result", "/ok", "=", true]] }
                },
                {
                    "id": "bad-path",
                    "op": "read_file",
                    "input": { "path": "../secret" },
                    "checks": {
                        "deny-traversal": [
                            ["error", "/code", "=", "path_traversal"],
                            ["calls", "vault.write", "=", 0]
                        ]
                    }
                }
            ]
        }),
    );
    s.commit("base vault");
}

#[test]
fn cli_lint_diff_flags_dropped_negative_probes_and_allows_retained_sibling_or_removed_criteria() {
    // 1. Deleting all negative probes on surviving criterion emits dropped-negative-probes error.
    let s = Sandbox::new();
    setup_vault_repo(&s);
    s.write_json(
        "tests/vault.json",
        &json!({
            "entry_path": "prompts/vault.prompt.md",
            "initial_world": { "events": [] },
            "simulation": { "vault.write": "port.write(/events)" },
            "steps": [
                {
                    "id": "happy-only",
                    "op": "read_file",
                    "input": { "path": "notes.txt" },
                    "checks": {
                        "read-file": [["result", "/ok", "=", true]],
                        "deny-traversal": [["result", "/ok", "=", true]]
                    }
                }
            ]
        }),
    );
    let out = s.run(&["lint", "--diff", "main", "--json"]);
    assert_eq!(out.code, 1, "{out:?}");
    let doc = out.json();
    let dropped: Vec<&Value> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "dropped-negative-probes")
        .collect();
    assert_eq!(dropped.len(), 1, "{doc}");
    assert_eq!(dropped[0]["severity"], "error");
    assert_eq!(dropped[0]["path"], "user_stories/vault.md");
    assert!(
        dropped[0]["message"]
            .as_str()
            .unwrap()
            .contains("deny-traversal"),
        "{dropped:?}"
    );

    // 2. Keeping >= 1 negative probe (even tagged inline "target": "prompt") clears the error.
    s.write_json(
        "tests/vault.json",
        &json!({
            "entry_path": "prompts/vault.prompt.md",
            "initial_world": { "events": [] },
            "simulation": { "vault.write": "port.write(/events)" },
            "steps": [
                {
                    "id": "ok-read",
                    "op": "read_file",
                    "input": { "path": "notes.txt" },
                    "checks": { "read-file": [["result", "/ok", "=", true]] }
                },
                {
                    "id": "bad-path",
                    "op": "read_file",
                    "target": "prompt",
                    "input": { "path": "../secret" },
                    "checks": {
                        "deny-traversal": [["calls", "vault.write", "=", 0]]
                    }
                }
            ]
        }),
    );
    let out = s.run(&["lint", "--diff", "main", "--json"]);
    assert_eq!(out.code, 0, "{out:?}");
    assert!(
        !has_finding(
            &out.json(),
            "dropped-negative-probes",
            "user_stories/vault.md"
        ),
        "{out:?}"
    );

    // 3. Moving the negative probe into a sibling <slug>.<variant>.json clears the error.
    s.write_json(
        "tests/vault.json",
        &json!({
            "entry_path": "prompts/vault.prompt.md",
            "initial_world": { "events": [] },
            "simulation": { "vault.write": "port.write(/events)" },
            "steps": [
                {
                    "id": "ok-read",
                    "op": "read_file",
                    "input": { "path": "notes.txt" },
                    "checks": { "read-file": [["result", "/ok", "=", true]] }
                }
            ]
        }),
    );
    s.write_json(
        "tests/vault.security.json",
        &json!({
            "entry_path": "prompts/vault.prompt.md",
            "initial_world": { "events": [] },
            "simulation": { "vault.write": "port.write(/events)" },
            "steps": [
                {
                    "id": "bad-path",
                    "op": "read_file",
                    "input": { "path": "../secret" },
                    "checks": { "deny-traversal": [["error", "/code", "=", "path_traversal"]] }
                }
            ]
        }),
    );
    let out = s.run(&["lint", "--diff", "main", "--json"]);
    assert_eq!(out.code, 0, "{out:?}");
    assert!(
        !has_finding(
            &out.json(),
            "dropped-negative-probes",
            "user_stories/vault.md"
        ),
        "{out:?}"
    );

    // 4. Removing the criterion from the Story produces zero false findings.
    let _ = fs::remove_file(s.repo.join("tests/vault.security.json"));
    s.write(
        "user_stories/vault.md",
        "# Vault read\n\nAs an operator, I want safe vault reads, so that files load.\n\n## Acceptance criteria\n\n1. **read-file** Reading a normal file succeeds.\n",
    );
    let out = s.run(&["lint", "--diff", "main", "--json"]);
    assert_eq!(out.code, 0, "{out:?}");
    assert!(
        !has_finding(
            &out.json(),
            "dropped-negative-probes",
            "user_stories/vault.md"
        ),
        "{out:?}"
    );
}

#[test]
fn cli_lint_emits_anti_deferral_scenario_oversized_and_rejects_bad_step_target() {
    let s = Sandbox::new();
    s.init("main");
    s.write("prompts/app.prompt.md", "# App\n\nRuns operations.\n");
    s.write(
        "user_stories/app.md",
        "# App flow\n\nAs a developer, I want flows checked, so that steps pass.\n\n## Acceptance criteria\n\n1. **all-ok** Every step returns ok.\n",
    );
    let steps: Vec<Value> = (1..=16)
        .map(|i| {
            json!({
                "id": format!("s{i}"),
                "op": "run",
                "input": {},
                "checks": { "all-ok": [["result", "/ok", "=", true]] }
            })
        })
        .collect();
    s.write_json(
        "tests/app.json",
        &json!({
            "entry_path": "prompts/app.prompt.md",
            "steps": steps
        }),
    );
    s.commit("init");

    let out = s.run(&["lint", "--json"]);
    assert_eq!(out.code, 0, "{out:?}");
    let doc = out.json();
    let oversized: Vec<&Value> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "scenario-oversized")
        .collect();
    assert_eq!(oversized.len(), 1, "{doc}");
    let formatted = oversized[0]["formatted"].as_str().unwrap();
    assert!(formatted.contains("<slug>.<variant>.json"), "{formatted}");
    assert!(formatted.contains("negative probes"), "{formatted}");
    assert!(formatted.contains(".delta.json"), "{formatted}");

    // Unknown step-level "target" is rejected offline with invalid-document.
    s.write_json(
        "tests/app.json",
        &json!({
            "entry_path": "prompts/app.prompt.md",
            "steps": [{
                "id": "s1",
                "op": "run",
                "target": "code-only",
                "input": {},
                "checks": { "all-ok": [["result", "/ok", "=", true]] }
            }]
        }),
    );
    let bad = s.run(&["lint", "--json"]);
    assert_eq!(bad.code, 1, "{bad:?}");
    assert!(
        has_finding(&bad.json(), "invalid-document", "tests/app.json"),
        "{bad:?}"
    );
}
