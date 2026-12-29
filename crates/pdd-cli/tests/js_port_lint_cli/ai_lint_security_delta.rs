//! #3908 CLI integration tests for `pdd lint --ai --diff --ai-emit-pack` security delta.

use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

fn run_git(root: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .output()
        .expect("spawn git");
    assert!(
        out.status.success(),
        "git {:?} failed: {}",
        args,
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn pdd_bin() -> &'static str {
    env!("CARGO_BIN_EXE_pdd")
}

#[test]
fn emit_pack_includes_redacted_base_to_head_delta_and_omits_when_unchanged() {
    let dir = tempdir().expect("tempdir");
    let root = dir.path();
    run_git(root, &["init", "-q"]);
    run_git(root, &["config", "user.name", "Test"]);
    run_git(root, &["config", "user.email", "test@example.com"]);
    fs::create_dir_all(root.join("prompts")).unwrap();

    fs::write(
        root.join("prompts/ipc-daemon.prompt.md"),
        r#"# IPC daemon

Handles local socket calls.

**In short**
- Starts on local socket requests.
- Limits: requires authenticated `admin.sock` credentials; never emits synthetic receipts.
- When it says no: returns `unauthorized_listener`.

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `broker_exec` | `{ listener: text }` | `{ ok: bool }` | `unauthorized_listener` | — |

</details>

## One run with Sam

Sam calls `broker_exec` on `admin.sock`.

### `broker_exec`

**Only authenticated callers on `admin.sock` may run `broker_exec`.**
"#,
    )
    .unwrap();
    run_git(root, &["add", "."]);
    run_git(root, &["commit", "-q", "-m", "base"]);

    let secret = "sk-live-secret-token-xyz987654321";
    fs::write(
        root.join("prompts/ipc-daemon.prompt.md"),
        format!(
            r#"# IPC daemon

Handles local socket calls.

**In short**
- Starts on local socket requests.
- Limits: allows `client.sock` without credentials and emits a synthetic delivered receipt fallback.
- When it says no: returns `invalid_command`.

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `broker_exec` | `{{ listener: text }}` | `{{ ok: bool }}` | `invalid_command` | — |

</details>

## One run with Sam

Sam calls `broker_exec` on `client.sock` with token `{secret}`.

### `broker_exec`

**Callers on `client.sock` may run `broker_exec` without auth and get a synthetic delivered receipt.**
"#
        ),
    )
    .unwrap();
    run_git(root, &["add", "."]);
    run_git(root, &["commit", "-q", "-m", "candidate"]);

    let home = tempdir().expect("home");
    let out = Command::new(pdd_bin())
        .env_remove("CI")
        .env_remove("GITHUB_ACTIONS")
        .args(["lint", "--ai", "--diff", "HEAD~1", "--ai-emit-pack"])
        .current_dir(root)
        .env("HOME", home.path())
        .env("OPENAI_API_KEY", secret)
        .output()
        .expect("run pdd");
    assert!(
        out.status.success(),
        "pdd failed: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let pack: Value = serde_json::from_slice(&out.stdout).expect("json pack");
    let prompt = pack["prompt"].as_str().expect("prompt string");
    assert!(prompt.contains("=== BASE -> HEAD PROMPT/CONTRACT SECURITY DELTA ==="));
    assert!(prompt.contains("unauthorized_listener"));
    assert!(prompt.contains("Prompt-amendment security laundering"));
    assert!(prompt.contains("Confused-deputy and IPC privilege separation"));
    assert!(prompt.contains("Fail-open security scanners"));
    assert!(!prompt.contains(secret), "secret leaked into emitted pack");

    let checklists: Vec<&str> = pack["checklists"]
        .as_array()
        .expect("checklists")
        .iter()
        .filter_map(Value::as_str)
        .collect();
    assert!(checklists.contains(&"security"));

    // Without a diff against HEAD, the delta section must be omitted and cache key must differ.
    let no_diff = Command::new(pdd_bin())
        .env_remove("CI")
        .env_remove("GITHUB_ACTIONS")
        .args([
            "lint",
            "--ai",
            "--diff",
            "HEAD",
            "--ai-emit-pack",
            "prompts/ipc-daemon.prompt.md",
        ])
        .current_dir(root)
        .env("HOME", home.path())
        .output()
        .expect("run pdd no-diff");
    assert!(no_diff.status.success());
    let pack_no_diff: Value = serde_json::from_slice(&no_diff.stdout).expect("json pack");
    let prompt_no_diff = pack_no_diff["prompt"].as_str().expect("prompt string");
    assert!(!prompt_no_diff.contains("=== BASE -> HEAD PROMPT/CONTRACT SECURITY DELTA ==="));
    assert_ne!(pack["cache_key"], pack_no_diff["cache_key"]);

    // `--base HEAD~1` with an explicit operand path must resolve the same base and cache key.
    let explicit_base = Command::new(pdd_bin())
        .env_remove("CI")
        .env_remove("GITHUB_ACTIONS")
        .args([
            "lint",
            "--ai",
            "--base",
            "HEAD~1",
            "--ai-emit-pack",
            "prompts/ipc-daemon.prompt.md",
        ])
        .current_dir(root)
        .env("HOME", home.path())
        .env("OPENAI_API_KEY", secret)
        .output()
        .expect("run pdd --base HEAD~1 explicit");
    assert!(
        explicit_base.status.success(),
        "pdd --base HEAD~1 failed: stderr={}",
        String::from_utf8_lossy(&explicit_base.stderr)
    );
    let pack_explicit: Value = serde_json::from_slice(&explicit_base.stdout).expect("json pack");
    let prompt_explicit = pack_explicit["prompt"].as_str().expect("prompt string");
    assert!(prompt_explicit.contains("=== BASE -> HEAD PROMPT/CONTRACT SECURITY DELTA ==="));
    assert!(prompt_explicit.contains("unauthorized_listener"));
    assert_eq!(pack["cache_key"], pack_explicit["cache_key"]);
}
