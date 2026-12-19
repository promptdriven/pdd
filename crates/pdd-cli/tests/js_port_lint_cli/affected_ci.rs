#![cfg(unix)]

use serde_json::{json, Value};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

fn git(dir: &Path, args: &[&str]) {
    let st = Command::new("git")
        .args(args)
        .current_dir(dir)
        .status()
        .unwrap();
    assert!(st.success(), "git {args:?}");
}

fn init_git(dir: &Path) {
    git(dir, &["init", "-q"]);
    git(dir, &["config", "user.email", "test@example.com"]);
    git(dir, &["config", "user.name", "Test User"]);
}

fn commit_all(dir: &Path) {
    git(dir, &["add", "-A"]);
    git(dir, &["commit", "-q", "-m", "fixture"]);
}

fn write_file(root: &Path, rel: &str, content: &str) {
    let abs = root.join(rel);
    fs::create_dir_all(abs.parent().unwrap()).unwrap();
    fs::write(abs, content).unwrap();
}

#[test]
fn target_code_affected_scoping_and_inline_prompt_only_steps_work_end_to_end() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    init_git(root);

    let billing_bin = root.join("src/billing.sh");
    write_file(
        root,
        "src/billing.sh",
        "#!/bin/sh\n# Prompt: prompts/billing.prompt.md\nprintf 'billing-ok'\n",
    );
    fs::set_permissions(&billing_bin, fs::Permissions::from_mode(0o755)).unwrap();

    // Unimplemented orders binary intentionally exits 1 if invoked during billing-only PR.
    let orders_bin = root.join("src/orders.sh");
    write_file(
        root,
        "src/orders.sh",
        "#!/bin/sh\n# Prompt: prompts/orders.prompt.md\nprintf 'orders-ok'\n",
    );
    fs::set_permissions(&orders_bin, fs::Permissions::from_mode(0o755)).unwrap();

    write_file(
        root,
        "pdd.json",
        &serde_json::to_string_pretty(&json!({
            "code": {
                "commands": {
                    "prompts/billing.prompt.md": billing_bin.to_string_lossy(),
                    "prompts/orders.prompt.md": orders_bin.to_string_lossy()
                }
            }
        }))
        .unwrap(),
    );
    write_file(
        root,
        "prompts/billing.prompt.md",
        "# Billing\n\nPrints billing-ok.\n",
    );
    write_file(
        root,
        "prompts/orders.prompt.md",
        "# Orders\n\nPrints orders-ok.\n",
    );
    write_file(
        root,
        "user_stories/billing.md",
        "# Billing\n\n## Acceptance criteria\n\n1. **bill-ok** Prints billing-ok.\n",
    );
    write_file(
        root,
        "user_stories/orders.md",
        "# Orders\n\n## Acceptance criteria\n\n1. **create-order** Prints orders-ok.\n2. **apply-coupon** Applies coupon in Prompt Space.\n",
    );
    write_file(
        root,
        "tests/billing.json",
        &serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/billing.prompt.md",
            "steps": [{
                "id": "b1",
                "op": "main",
                "input": { "argv": [] },
                "checks": { "bill-ok": [["result", "/stdout", "=", "billing-ok"]] }
            }]
        }))
        .unwrap(),
    );
    write_file(
        root,
        "tests/orders.json",
        &serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/orders.prompt.md",
            "steps": [
                {
                    "id": "o1",
                    "op": "main",
                    "input": { "argv": [] },
                    "checks": { "create-order": [["result", "/stdout", "=", "orders-ok"]] }
                },
                {
                    "id": "o2-coupon",
                    "op": "main",
                    "target": "prompt",
                    "input": { "argv": ["--coupon", "SAVE10"] },
                    "checks": { "apply-coupon": [["result", "/stdout", "=", "discount-10"]] }
                }
            ]
        }))
        .unwrap(),
    );
    git(root, &["checkout", "-b", "main"]);
    commit_all(root);

    let run_pdd = |args: &[&str]| -> (i32, Value, String) {
        let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(args)
            .current_dir(root)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        let doc: Value = serde_json::from_str(&stdout)
            .unwrap_or_else(|e| panic!("bad JSON ({e}): stdout={stdout:?} stderr={stderr:?}"));
        (out.status.code().unwrap_or(-1), doc, stderr)
    };

    // 1. Empty diff (--base main when clean at main) MUST fail closed to code-full (NEVER prompt-only).
    let (code, doc, _) = run_pdd(&[
        "test",
        "--target",
        "code",
        "--affected",
        "--base",
        "main",
        "--json",
    ]);
    assert_eq!(code, 0, "{doc}");
    assert_eq!(doc["affected_mode"], "code-full");
    assert_eq!(doc["fallback_reason"], "shared-config-or-unowned-code");
    assert_eq!(doc["skipped_prompt_only"], 1);
    // Orders has a skipped_prompt_only step so it must NOT get a code verification record;
    // billing has zero skipped steps so it DOES get a code verification record.
    let records_dir = root.join(".pdd/records");
    assert!(
        records_dir.join("prompts/billing.json").is_file(),
        "billing should get code verification record"
    );
    assert!(
        !records_dir.join("prompts/orders.json").exists(),
        "orders with target:prompt step must NOT get code verification record"
    );
    let _ = fs::remove_dir_all(&records_dir);

    // 2. Prompt-only diff skips code execution cleanly with exit 0.
    write_file(
        root,
        "prompts/orders.prompt.md",
        "# Orders\n\nPrints orders-ok (updated).\n",
    );
    let (code, doc, _) = run_pdd(&[
        "test",
        "--target",
        "code",
        "--affected",
        "--base",
        "main",
        "--json",
    ]);
    assert_eq!(code, 0, "{doc}");
    assert_eq!(doc["affected_mode"], "prompt-only");
    assert_eq!(doc["run_prompt_space"], true);
    assert_eq!(doc["run_code_space"], false);
    assert_eq!(doc["selected_code_scenarios"], json!([]));
    assert_eq!(doc["stories"], json!([]));
    assert!(
        !records_dir.exists(),
        "prompt-only must not write code records"
    );

    // 3. Code diff on src/billing.sh (+ prompt-only edit on orders) runs ONLY billing,
    // leaving orders untouched even if orders' code is failing.
    write_file(
        root,
        "src/billing.sh",
        "#!/bin/sh\n# Prompt: prompts/billing.prompt.md\n# changed\nprintf 'billing-ok'\n",
    );
    let (code, doc, _) = run_pdd(&[
        "test",
        "--target",
        "code",
        "--affected",
        "--base",
        "main",
        "--json",
    ]);
    assert_eq!(code, 0, "{doc}");
    assert_eq!(doc["affected_mode"], "code-affected");
    assert_eq!(doc["run_code_space"], true);
    assert_eq!(
        doc["selected_code_scenarios"],
        json!(["tests/billing.json"])
    );
    assert_eq!(doc["stories"].as_array().unwrap().len(), 1);
    assert_eq!(doc["stories"][0]["story"], "user_stories/billing.md");

    // 3b. Subdirectory invocation of `--target code --affected` in `code-affected` mode resolves
    // repo-root-relative selected scenarios cleanly and exits 0 (regression for P1 subdir bug).
    let sub_out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args([
            "test",
            "--target",
            "code",
            "--affected",
            "--base",
            "main",
            "--json",
        ])
        .current_dir(root.join("src"))
        .output()
        .unwrap();
    let sub_stdout = String::from_utf8_lossy(&sub_out.stdout).into_owned();
    let sub_stderr = String::from_utf8_lossy(&sub_out.stderr).into_owned();
    let sub_doc: Value = serde_json::from_str(&sub_stdout)
        .unwrap_or_else(|e| panic!("bad JSON ({e}): stdout={sub_stdout:?} stderr={sub_stderr:?}"));
    assert_eq!(
        sub_out.status.code(),
        Some(0),
        "{sub_doc} stderr={sub_stderr}"
    );
    assert_eq!(sub_doc["affected_mode"], "code-affected");
    assert_eq!(
        sub_doc["selected_code_scenarios"],
        json!(["tests/billing.json"])
    );
    assert_eq!(sub_doc["stories"].as_array().unwrap().len(), 1);
    assert_eq!(sub_doc["stories"][0]["story"], "user_stories/billing.md");

    // 4. Unowned code file falls back to code-full.
    write_file(root, "src/legacy.sh", "#!/bin/sh\necho legacy\n");
    let (code, doc, _) = run_pdd(&[
        "test",
        "--target",
        "code",
        "--affected",
        "--base",
        "main",
        "--json",
    ]);
    assert_eq!(code, 0, "{doc}");
    assert_eq!(doc["affected_mode"], "code-full");
    assert_eq!(doc["fallback_reason"], "shared-config-or-unowned-code");
    let _ = fs::remove_file(root.join("src/legacy.sh"));

    // 5. All-prompt-only scenario: single-Story exits 5, while multi-Story (`billing` passes +
    // `orders` all-`"target": "prompt"`) exits 0 under both plain `--target code` and `code-full`
    // while withholding code verification credit for `orders`.
    write_file(
        root,
        "tests/orders.json",
        &serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/orders.prompt.md",
            "steps": [
                {
                    "id": "o1-only-prompt",
                    "op": "main",
                    "target": "prompt",
                    "input": { "argv": [] },
                    "checks": {
                        "create-order": [["result", "/stdout", "=", "orders-ok"]],
                        "apply-coupon": [["result", "/stdout", "=", "orders-ok"]]
                    }
                }
            ]
        }))
        .unwrap(),
    );
    let (code, doc, _) = run_pdd(&["test", "--target", "code", "orders", "--json"]);
    assert_eq!(code, 5, "{doc}");
    assert_eq!(doc["skipped_prompt_only"], 1);
    assert_eq!(doc["stories"][0]["status"], "skipped_prompt_only");

    let _ = fs::remove_dir_all(&records_dir);
    let (code, doc, _) = run_pdd(&["test", "--target", "code", "--json"]);
    assert_eq!(code, 0, "{doc}");
    assert_eq!(doc["skipped_prompt_only"], 1);
    let stories = doc["stories"].as_array().unwrap();
    assert_eq!(stories.len(), 2, "{doc}");
    assert_eq!(stories[0]["story"], "user_stories/billing.md");
    assert_eq!(stories[0]["status"], "passed");
    assert_eq!(stories[1]["story"], "user_stories/orders.md");
    assert_eq!(stories[1]["status"], "skipped_prompt_only");
    assert!(
        records_dir.join("prompts/billing.json").is_file(),
        "billing should get code verification record in multi-Story run"
    );
    assert!(
        !records_dir.join("prompts/orders.json").exists(),
        "all-prompt-only orders must NOT get code verification record"
    );

    let _ = fs::remove_dir_all(&records_dir);
    write_file(root, "src/legacy.sh", "#!/bin/sh\necho legacy\n");
    let (code, doc, _) = run_pdd(&[
        "test",
        "--target",
        "code",
        "--affected",
        "--base",
        "main",
        "--json",
    ]);
    assert_eq!(code, 0, "{doc}");
    assert_eq!(doc["affected_mode"], "code-full");
    assert_eq!(doc["fallback_reason"], "shared-config-or-unowned-code");
    assert!(records_dir.join("prompts/billing.json").is_file());
    assert!(!records_dir.join("prompts/orders.json").exists());
    let _ = fs::remove_file(root.join("src/legacy.sh"));
}
