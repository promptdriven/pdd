//! End-to-end CLI integration tests for #3865:
//! - Declarative `pdd.json` `runtime.root` / `runtime.upload_allowlist` scoping
//! - Full repo-root local CLI support (`pdd lint`, `pdd status`, `pdd owner`, `pdd prove`, `pdd test --target code`)
//! - Cross-root navigation link handling (`lint.allowed_external_link_prefixes`)
//! - Fail-closed refusal on invalid config, unallowlisted paths, and symlinks.

use pdd_lint::rules::{lint_repo_project, ProjectLintRequest};
use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::tempdir;

fn pdd_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_pdd"))
}

fn write_file(root: &Path, rel: &str, content: &str) {
    let full = root.join(rel);
    if let Some(parent) = full.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(full, content).unwrap();
}

fn git(root: &Path, args: &[&str]) {
    let status = Command::new("git")
        .args(args)
        .current_dir(root)
        .status()
        .expect("git");
    assert!(status.success(), "git {args:?} failed");
}

fn init_git_with_commit(root: &Path) {
    git(root, &["init", "-q"]);
    git(root, &["config", "user.name", "Tester"]);
    git(root, &["config", "user.email", "tester@example.com"]);
    git(root, &["add", "."]);
    git(root, &["commit", "-q", "-m", "initial"]);
}

fn run_pdd(dir: &Path, args: &[&str], extra_env: &[(&str, &str)]) -> (i32, String, String) {
    let mut cmd = Command::new(pdd_bin());
    cmd.args(args)
        .current_dir(dir)
        .env_remove("CI")
        .env_remove("GITHUB_ACTIONS");
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    let out = cmd.output().expect("spawn pdd");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn build_private_brownfield_repo(root: &Path) {
    write_file(
        root,
        "pdd.json",
        r#"{
  "runtime": {
    "root": "runtime",
    "upload_allowlist": [
      "runtime/prompts/**",
      "runtime/user_stories/**",
      "runtime/tests/**",
      "runtime/contracts/**"
    ]
  },
  "code": {
    "commands": {
      "prompts/modules/billing.prompt.md": "node src/billing.mjs"
    }
  },
  "verify": {
    "test": "true"
  }
}
"#,
    );
    write_file(
        root,
        "src/billing.mjs",
        "// Prompt: prompts/modules/billing.prompt.md\nconsole.log('42');\n",
    );
    write_file(
        root,
        "prompts/modules/billing.prompt.md",
        "# Billing module\n\nPrints 42.\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Commands\n\nEntry: `main({ argv })`\n\n| Command | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `main` | `{ argv: text[] }` | `{ exit_code: int, stdout: text, stderr: text }` | — | — |\n\n</details>\n\n## Running billing\n\n### `main`\n\n**Prints `42` and exits `0`.**\n",
    );
    write_file(
        root,
        "user_stories/billing.md",
        "# Run local billing CLI\n\nAs a billing operator, I want to run billing locally, so that I see 42.\n\n## Acceptance criteria\n\n1. **prints-42** Running `billing` prints \"42\\n\" and exits with code 0.\n",
    );
    write_file(
        root,
        "tests/billing.json",
        r#"{
  "entry_path": "prompts/modules/billing.prompt.md",
  "steps": [
    {
      "id": "run",
      "op": "main",
      "input": { "argv": [] },
      "checks": {
        "prints-42": [
          ["result", "/exit_code", "=", 0],
          ["result", "/stdout", "=", "42\n"]
        ]
      }
    }
  ]
}
"#,
    );
    write_file(
        root,
        "runtime/prompts/app.prompt.md",
        "# Runtime app\n\nRoutes billing checks for hosted Prompt Space.\n\nSee local module spec [billing](../../prompts/modules/billing.prompt.md) for implementation notes.\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `ping` | `{}` | `{ ok: bool }` | — | — |\n\n</details>\n\n## Checking ping\n\n### `ping`\n\n**Returns `ok: true`.**\n",
    );
    write_file(
        root,
        "runtime/user_stories/app.md",
        "# Ping hosted runtime app\n\nAs an operator, I want to ping the hosted runtime app, so that I know it responds.\n\n## Acceptance criteria\n\n1. **ping-ok** Calling `ping` returns `ok: true`.\n",
    );
    write_file(
        root,
        "runtime/tests/app.json",
        r#"{
  "entry_path": "runtime/prompts/app.prompt.md",
  "steps": [
    {
      "id": "ping",
      "op": "ping",
      "input": {},
      "checks": {
        "ping-ok": [
          ["result", "/ok", "=", true]
        ]
      }
    }
  ]
}
"#,
    );
}

#[test]
fn repo_root_local_cli_works_while_hosted_commands_enforce_runtime_scope() {
    let tmp = tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    build_private_brownfield_repo(&root);
    init_git_with_commit(&root);

    // 1. Offline `pdd lint` runs at repo root, validates `runtime`, and resolves cross-root link to prompts/modules/billing.prompt.md with 0 errors.
    let (code, out, err) = run_pdd(&root, &["lint", "--json"], &[]);
    assert_eq!(code, 0, "lint failed:\n{out}\n{err}");
    let lint_doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(lint_doc["ok"], true);
    assert_eq!(lint_doc["counts"]["prompts"], 2);

    // 2. `pdd status --json` sees both runtime/ and root prompts/stories/tests.
    let (code, out, err) = run_pdd(&root, &["status", "--json"], &[]);
    assert_eq!(code, 0, "status failed:\n{out}\n{err}");
    let status_doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(status_doc["counts"]["prompts"], 2);
    assert_eq!(status_doc["counts"]["stories"], 2);

    // 3. `pdd owner src/billing.mjs` resolves owner prompt outside runtime/.
    let (code, out, err) = run_pdd(&root, &["owner", "src/billing.mjs"], &[]);
    assert_eq!(code, 0, "owner failed:\n{out}\n{err}");
    assert!(out.contains("prompts/modules/billing.prompt.md"), "{out}");

    // 4. `pdd test --target code billing` runs locally at repo root even though billing is outside runtime.upload_allowlist.
    let (code, out, err) = run_pdd(&root, &["test", "--target", "code", "billing"], &[]);
    assert_eq!(code, 0, "target code failed:\n{out}\n{err}");

    // 5. `pdd test --affected --files` scopes ONLY to runtime.upload_allowlist (never includes tests/billing.json).
    write_file(
        &root,
        "runtime/prompts/app.prompt.md",
        &format!(
            "{}\n",
            fs::read_to_string(root.join("runtime/prompts/app.prompt.md")).unwrap()
        ),
    );
    write_file(
        &root,
        "prompts/modules/billing.prompt.md",
        &format!(
            "{}\n",
            fs::read_to_string(root.join("prompts/modules/billing.prompt.md")).unwrap()
        ),
    );
    let (code, out, err) = run_pdd(&root, &["test", "--affected", "--files", "--json"], &[]);
    assert_eq!(code, 0, "affected --files failed:\n{out}\n{err}");
    let aff: Value = serde_json::from_str(&out).unwrap();
    let files: Vec<&str> = aff["files"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(Value::as_str)
        .collect();
    assert_eq!(files, vec!["runtime/tests/app.json"], "{aff}");

    // 6. Explicitly targeting unallowlisted files on hosted commands fails closed (exit 4) before Node runs.
    for args in [
        &["test", "tests/billing.json"][..],
        &["test", "--files", "tests/billing.json"][..],
        &["lint", "--remote", "prompts/modules/billing.prompt.md"][..],
        &["prompts/modules/billing.prompt.md"][..],
    ] {
        let (code, out, err) = run_pdd(&root, args, &[]);
        assert_eq!(code, 4, "args={args:?}\nout={out}\nerr={err}");
        assert!(
            err.contains("runtime-upload-outside-allowlist"),
            "args={args:?}\nerr={err}"
        );
    }

    // 7. JSON refusal envelope on `pdd test --json tests/billing.json`
    let (code, out, err) = run_pdd(&root, &["test", "--json", "tests/billing.json"], &[]);
    assert_eq!(code, 4, "{out}\n{err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(doc["exit_code"], 4);
    assert_eq!(
        doc["problems"][0]["code"],
        "runtime-upload-outside-allowlist"
    );
}

#[cfg(unix)]
#[test]
fn hosted_commands_fail_closed_on_symlink_target_and_symlink_pdd_json() {
    use std::os::unix::fs::symlink;

    let tmp = tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    build_private_brownfield_repo(&root);
    symlink(
        root.join("src/billing.mjs"),
        root.join("runtime/prompts/leak.prompt.md"),
    )
    .unwrap();
    init_git_with_commit(&root);

    // Symlink inside runtime/ fails closed with runtime-upload-symlink (exit 4)
    // both on explicit operands AND on unscoped `pdd test` / `--files` / `--affected --files`!
    for args in [
        &["test", "runtime/prompts/leak.prompt.md"][..],
        &["runtime/prompts/leak.prompt.md"][..],
        &["test", "--files"][..],
        &["test", "--affected", "--files"][..],
        &["test"][..],
    ] {
        let (code, out, err) = run_pdd(&root, args, &[]);
        assert_eq!(code, 4, "args={args:?}\nout={out}\nerr={err}");
        assert!(
            err.contains("runtime-upload-symlink"),
            "args={args:?}\nerr={err}"
        );
    }

    // Symlinked pdd.json fails closed across hosted commands
    let outside = tempdir().unwrap();
    write_file(
        outside.path(),
        "ext-pdd.json",
        r#"{"runtime":{"root":"runtime"}}"#,
    );
    fs::remove_file(root.join("pdd.json")).unwrap();
    symlink(outside.path().join("ext-pdd.json"), root.join("pdd.json")).unwrap();

    for args in [
        &["test", "--files"][..],
        &["test", "--affected", "--files"][..],
        &["lint", "--remote"][..],
        &["runtime/prompts/app.prompt.md"][..],
        &["mcp"][..],
    ] {
        let (code, out, err) = run_pdd(&root, args, &[]);
        assert_eq!(code, 4, "args={args:?}\nout={out}\nerr={err}");
        assert!(
            err.contains("runtime-config-unsafe"),
            "args={args:?}\nerr={err}"
        );
    }
}

#[test]
fn lint_validates_runtime_config_and_cross_root_allowed_external_link_prefixes() {
    let tmp = tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();

    // Projected-subdir scenario: prompt links outside repo root to ../../prompts/modules/...
    write_file(
        &root,
        "prompts/app.prompt.md",
        "# App\n\nSee [policy](../../prompts/modules/src/pkg/policy.py.prompt.md).\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `run` | `{}` | `{ ok: bool }` | — | — |\n\n</details>\n\n## Running\n\n### `run`\n\n**Returns `ok: true`.**\n",
    );
    init_git_with_commit(&root);

    // Without allowed_external_link_prefixes -> broken-relative-link error suggesting the config key
    let (code, out, err) = run_pdd(&root, &["lint", "--json"], &[]);
    assert_eq!(code, 1, "{out}\n{err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    let findings = doc["findings"].as_array().unwrap();
    assert!(
        findings.iter().any(|f| f["code"] == "broken-relative-link"
            && f["message"]
                .as_str()
                .unwrap_or("")
                .contains("lint.allowed_external_link_prefixes")),
        "{findings:?}"
    );

    // With allowed_external_link_prefixes -> non-Dependencies navigation link passes cleanly!
    write_file(
        &root,
        "pdd.json",
        r#"{"lint":{"allowed_external_link_prefixes":["../../prompts/modules/"]}}"#,
    );
    let (code, out, err) = run_pdd(&root, &["lint", "--json"], &[]);
    assert_eq!(code, 0, "{out}\n{err}");

    // Base-trust check: adding allowed_external_link_prefixes only in working tree is untrusted under enforce_base_trust
    let base_result = lint_repo_project(ProjectLintRequest {
        root: &root,
        files: None,
        prompt_paths: None,
        test_paths: None,
        scope: None,
        config: None,
        workspace_policy: None,
        trust_base_ref: Some("HEAD"),
        enforce_base_trust: true,
    });
    assert!(
        !base_result.ok(),
        "working-tree allowed_external_link_prefixes must not suppress base-trusted lint"
    );
    assert!(
        base_result
            .untrusted_config_overrides()
            .iter()
            .any(|s| s == "lint.allowed_external_link_prefixes:../../prompts/modules/"),
        "{:?}",
        base_result.untrusted_config_overrides()
    );

    // ## Dependencies links are NEVER exempted by allowed_external_link_prefixes!
    write_file(
        &root,
        "prompts/app.prompt.md",
        "# App\n\nSee [policy](../../prompts/modules/src/pkg/policy.py.prompt.md).\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `run` | `{}` | `{ ok: bool }` | — | — |\n\n## Dependencies\n\n- [policy](../../prompts/modules/src/pkg/policy.py.prompt.md)\n\n</details>\n\n## Running\n\n### `run`\n\n**Returns `ok: true`.**\n",
    );
    let (code, out, err) = run_pdd(&root, &["lint", "--json"], &[]);
    assert_eq!(code, 1, "{out}\n{err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    let findings = doc["findings"].as_array().unwrap();
    assert!(
        findings
            .iter()
            .any(|f| f["code"] == "broken-dependency-link"),
        "{findings:?}"
    );
    assert!(
        !findings.iter().any(|f| f["code"] == "broken-relative-link"),
        "non-dependency link should remain exempted: {findings:?}"
    );

    // Traversal after an allowed prefix is NOT exempted!
    write_file(
        &root,
        "prompts/app.prompt.md",
        "# App\n\nSee [escape](../../prompts/modules/../../escape.prompt.md).\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `run` | `{}` | `{ ok: bool }` | — | — |\n\n</details>\n\n## Running\n\n### `run`\n\n**Returns `ok: true`.**\n",
    );
    let (code, out, err) = run_pdd(&root, &["lint", "--json"], &[]);
    assert_eq!(code, 1, "{out}\n{err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert!(
        doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "broken-relative-link"),
        "traversal after allowed prefix must not be exempted: {out}"
    );

    // Invalid runtime config in pdd.json fails offline lint with pdd-config-invalid
    write_file(
        &root,
        "pdd.json",
        r#"{"runtime":{"allowlist":["runtime/**"]}}"#,
    );
    let (code, out, err) = run_pdd(&root, &["lint", "--json"], &[]);
    assert_eq!(code, 1, "{out}\n{err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert!(
        doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "pdd-config-invalid"
                && f["message"]
                    .as_str()
                    .unwrap_or("")
                    .contains("runtime-config-invalid")),
        "{doc}"
    );

    // Blank/wildcard-only allowed_external_link_prefixes (like "../") rejected
    write_file(
        &root,
        "pdd.json",
        r#"{"lint":{"allowed_external_link_prefixes":["../"]}}"#,
    );
    let (code, out, err) = run_pdd(&root, &["lint", "--json"], &[]);
    assert_eq!(code, 1, "{out}\n{err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert!(
        doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "pdd-config-invalid"),
        "{doc}"
    );
}

#[test]
fn cli_runtime_include_and_legacy_pdd_source_lint_status_and_preflight() {
    let tmp = tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    git(&root, &["init", "-q"]);

    write_file(
        &root,
        "prompts/app.prompt.md",
        "# App\n\nRuns a ping check.\n\nReturns ok.\n\n**In short**\n- Starts when called.\n- Limits: none.\n- Failure: never fails.\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `ping` | `{}` | `{ ok: bool }` | — | — |\n\n</details>\n\n## Running\n\nSam calls `ping` and gets `ok: true`.\n\n### `ping`\n\n**Returns `ok: true`.**\n",
    );
    write_file(
        &root,
        "user_stories/app.md",
        "# Ping\n\nAs a maintainer, I want to ping the app, so that it confirms health.\n\n## Acceptance criteria\n\n1. **ping-ok** Calling `ping` returns `ok: true`.\n",
    );
    write_file(
        &root,
        "tests/app.json",
        r#"{"entry_path":"prompts/app.prompt.md","steps":[{"id":"s1","op":"ping","input":{},"checks":{"ping-ok":[["result","/ok","=",true]]}}]}"#,
    );
    write_file(&root, "docs/shared-policy.md", "# Shared Policy\n");
    write_file(&root, "data/menu.json", "{\"items\":[]}\n");

    // 1. Standard repo without pdd.json or pdd-source.json passes lint & status with 0 warnings
    let (code, out, err) = run_pdd(&root, &["lint", "--json"], &[]);
    assert_eq!(code, 0, "standard repo lint failed:\n{out}\n{err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(doc["warnings"].as_array().unwrap().len(), 0, "{doc}");
    assert_eq!(doc["problems"].as_array().unwrap().len(), 0, "{doc}");

    let (code, out, err) = run_pdd(&root, &["status"], &[]);
    assert_eq!(code, 0, "standard repo status failed:\n{out}\n{err}");

    // 2. Legacy pdd-source.json emits soft deprecated-source-config warning while exiting 0
    write_file(
        &root,
        "pdd-source.json",
        r#"{"include":["docs/shared-policy.md"]}"#,
    );
    let (code, out, err) = run_pdd(&root, &["lint", "--json"], &[]);
    assert_eq!(
        code, 0,
        "legacy pdd-source.json should still exit 0:\n{out}\n{err}"
    );
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(doc["problems"].as_array().unwrap().len(), 0, "{doc}");
    let findings = doc["findings"].as_array().unwrap();
    assert!(
        findings
            .iter()
            .any(|f| f["code"] == "deprecated-source-config"
                && f["severity"] == "warn"
                && f["message"]
                    .as_str()
                    .unwrap_or("")
                    .contains("runtime.include")),
        "{doc}"
    );

    // 3. Both pdd.json runtime.include and pdd-source.json: lint warns that pdd-source.json is ignored
    write_file(
        &root,
        "pdd.json",
        r#"{"runtime":{"include":["data/menu.json"]}}"#,
    );
    let (code, out, err) = run_pdd(&root, &["lint", "--json"], &[]);
    assert_eq!(code, 0, "coexistence should warn and exit 0:\n{out}\n{err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert!(
        doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "deprecated-source-config"
                && f["message"].as_str().unwrap_or("").contains("ignored")),
        "{doc}"
    );

    // 4. Removing pdd-source.json leaves pdd.json runtime.include clean with 0 warnings
    fs::remove_file(root.join("pdd-source.json")).unwrap();
    let (code, out, err) = run_pdd(&root, &["lint", "--json"], &[]);
    assert_eq!(code, 0, "canonical runtime.include failed:\n{out}\n{err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(doc["warnings"].as_array().unwrap().len(), 0, "{doc}");
    assert_eq!(doc["problems"].as_array().unwrap().len(), 0, "{doc}");

    let (code, out, err) = run_pdd(&root, &["status"], &[]);
    assert_eq!(code, 0, "status with runtime.include failed:\n{out}\n{err}");

    // 5. Invalid runtime.include (glob or traversal) fails offline lint with pdd-config-invalid
    write_file(
        &root,
        "pdd.json",
        r#"{"runtime":{"include":["docs/*.md"]}}"#,
    );
    let (code, out, err) = run_pdd(&root, &["lint", "--json"], &[]);
    assert_eq!(
        code, 1,
        "invalid runtime.include should fail lint:\n{out}\n{err}"
    );
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert!(
        doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "pdd-config-invalid"),
        "{doc}"
    );

    // 6. runtime.include outside runtime.root fails closed with exit 4 on pdd test --files
    write_file(
        &root,
        "pdd.json",
        r#"{"runtime":{"root":"runtime","upload_allowlist":["runtime/**"],"include":["docs/shared-policy.md"]}}"#,
    );
    let (code, out, err) = run_pdd(&root, &["test", "--files"], &[]);
    assert_eq!(
        code, 4,
        "out-of-scope runtime.include must fail closed with exit 4:\n{out}\n{err}"
    );
    assert!(
        err.contains("runtime-upload-outside-allowlist"),
        "expected runtime-upload-outside-allowlist in stderr, got: {err}"
    );

    // 7. Malformed legacy pdd-source.json fails offline lint with invalid-json
    fs::remove_file(root.join("pdd.json")).unwrap();
    write_file(&root, "pdd-source.json", "{bad-json");
    let (code, out, err) = run_pdd(&root, &["lint", "--json"], &[]);
    assert_eq!(
        code, 1,
        "malformed pdd-source.json should fail lint:\n{out}\n{err}"
    );
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert!(
        doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "invalid-json" && f["path"] == "pdd-source.json"),
        "{doc}"
    );

    // 8. Unscoped (configured: false) runtime.include pointing to a symlink fails closed with exit 4
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        fs::remove_file(root.join("pdd-source.json")).unwrap();
        let outside = tempdir().unwrap();
        write_file(outside.path(), "secret.txt", "SECRET=1\n");
        symlink(
            outside.path().join("secret.txt"),
            root.join("data/leak.txt"),
        )
        .unwrap();
        write_file(
            &root,
            "pdd.json",
            r#"{"runtime":{"include":["data/leak.txt"]}}"#,
        );
        let (code, out, err) = run_pdd(&root, &["test", "--files"], &[]);
        assert_eq!(
            code, 4,
            "unscoped symlinked runtime.include must fail closed with exit 4:\n{out}\n{err}"
        );
        assert!(
            err.contains("runtime-upload-symlink"),
            "expected runtime-upload-symlink in stderr, got: {err}"
        );
    }
}

#[test]
fn cli_affected_files_init_and_legacy_source_edge_cases() {
    let tmp = tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    git(&root, &["init", "-q"]);
    git(&root, &["config", "user.email", "test@example.com"]);
    git(&root, &["config", "user.name", "Test User"]);

    // 1. `pdd init` in a fresh repo creates zero pdd-*.json files and keeps pdd.json optional
    let (code, out, err) = run_pdd(&root, &["init"], &[]);
    assert_eq!(code, 0, "pdd init failed:\n{out}\n{err}");
    assert!(
        !root.join("pdd.json").exists(),
        "pdd.json must stay optional"
    );
    assert!(!root.join("pdd-source.json").exists());
    assert!(!root.join("pdd-bindings.json").exists());
    assert!(!root.join("pdd-workspace.json").exists());

    write_file(
        &root,
        "prompts/app.prompt.md",
        "# App\n\nRuns a ping check.\n\nReturns ok.\n\n**In short**\n- Starts when called.\n- Limits: none.\n- Failure: never fails.\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `ping` | `{}` | `{ ok: bool }` | — | — |\n\n</details>\n\n## Running\n\nSam calls `ping` and gets `ok: true`.\n\n### `ping`\n\n**Returns `ok: true`.**\n",
    );
    write_file(
        &root,
        "user_stories/app.md",
        "# Ping\n\nAs a maintainer, I want to ping the app, so that it confirms health.\n\n## Acceptance criteria\n\n1. **ping-ok** Calling `ping` returns `ok: true`.\n",
    );
    write_file(
        &root,
        "tests/app.json",
        r#"{"entry_path":"prompts/app.prompt.md","steps":[{"id":"s1","op":"ping","input":{},"checks":{"ping-ok":[["result","/ok","=",true]]}}]}"#,
    );
    write_file(&root, "data/menu.json", "{\"items\":[\"tea\"]}\n");
    write_file(
        &root,
        "pdd.json",
        r#"{"runtime":{"include":["data/menu.json"]}}"#,
    );
    git(&root, &["add", "-A"]);
    git(&root, &["commit", "-q", "-m", "base"]);

    // 2. Editing a file declared in runtime.include selects all candidate Story tests in `--affected --files`
    write_file(
        &root,
        "data/menu.json",
        "{\"items\":[\"tea\",\"coffee\"]}\n",
    );
    let (code, out, err) = run_pdd(&root, &["test", "--affected", "--files", "--json"], &[]);
    assert_eq!(
        code, 0,
        "affected --files with changed include failed:\n{out}\n{err}"
    );
    let doc: Value = serde_json::from_str(&out).unwrap();
    let files: Vec<&str> = doc["files"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(Value::as_str)
        .collect();
    assert_eq!(files, vec!["tests/app.json"], "{doc}");
    assert!(
        err.trim().is_empty(),
        "canonical runtime.include must not warn: {err}"
    );

    // 3. Removing runtime.include from pdd.json still triggers `--affected --files` (via base anchor)
    write_file(&root, "data/menu.json", "{\"items\":[\"tea\"]}\n");
    write_file(&root, "pdd.json", "{}");
    let (code, out, err) = run_pdd(&root, &["test", "--affected", "--files", "--json"], &[]);
    assert_eq!(
        code, 0,
        "affected --files after removing runtime.include failed:\n{out}\n{err}"
    );
    let doc: Value = serde_json::from_str(&out).unwrap();
    let files: Vec<&str> = doc["files"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(Value::as_str)
        .collect();
    assert_eq!(files, vec!["tests/app.json"], "{doc}");

    // 4. Legacy pdd-source.json emits soft deprecation warning on `--affected --files`
    write_file(
        &root,
        "pdd-source.json",
        r#"{"include":["data/menu.json"]}"#,
    );
    let (code, out, err) = run_pdd(&root, &["test", "--affected", "--files", "--json"], &[]);
    assert_eq!(
        code, 0,
        "affected --files with legacy pdd-source.json failed:\n{out}\n{err}"
    );
    assert!(
        err.contains("pdd-source.json is deprecated") && err.contains("runtime.include"),
        "expected deprecation warning on stderr, got: {err}"
    );

    // 5. Out-of-allowlist runtime.include fails closed with exit 4 on `--affected --files`
    fs::remove_file(root.join("pdd-source.json")).unwrap();
    write_file(
        &root,
        "pdd.json",
        r#"{"runtime":{"root":"runtime","upload_allowlist":["runtime/**"],"include":["data/menu.json"]}}"#,
    );
    let (code, out, err) = run_pdd(&root, &["test", "--affected", "--files"], &[]);
    assert_eq!(
        code, 4,
        "out-of-allowlist include must fail closed on --affected --files:\n{out}\n{err}"
    );
    assert!(err.contains("runtime-upload-outside-allowlist"), "{err}");

    // 6. Suppressible deprecated-source-config warning in pdd lint
    write_file(
        &root,
        "pdd.json",
        r#"{"lint":{"rules":{"deprecated-source-config":"off"}}}"#,
    );
    write_file(
        &root,
        "pdd-source.json",
        r#"{"include":["data/menu.json"]}"#,
    );
    let (code, out, err) = run_pdd(&root, &["lint", "--json"], &[]);
    assert_eq!(
        code, 0,
        "suppressed deprecated-source-config failed:\n{out}\n{err}"
    );
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(doc["warnings"].as_array().unwrap().len(), 0, "{doc}");

    // 7. Non-regular pdd-source.json (directory) fails offline lint with pdd-config-invalid
    fs::remove_file(root.join("pdd-source.json")).unwrap();
    fs::create_dir(root.join("pdd-source.json")).unwrap();
    let (code, out, err) = run_pdd(&root, &["lint", "--json"], &[]);
    assert_eq!(
        code, 1,
        "directory pdd-source.json should fail lint:\n{out}\n{err}"
    );
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert!(
        doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "pdd-config-invalid" && f["path"] == "pdd-source.json"),
        "{doc}"
    );
    fs::remove_dir(root.join("pdd-source.json")).unwrap();

    // 8. Unscoped symlinked runtime.include fails closed with exit 4 on `--affected --files`
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let outside = tempdir().unwrap();
        write_file(outside.path(), "secret.txt", "SECRET=1\n");
        symlink(
            outside.path().join("secret.txt"),
            root.join("data/leak.txt"),
        )
        .unwrap();
        write_file(
            &root,
            "pdd.json",
            r#"{"runtime":{"include":["data/leak.txt"]}}"#,
        );
        let (code, out, err) = run_pdd(&root, &["test", "--affected", "--files"], &[]);
        assert_eq!(
            code, 4,
            "unscoped symlinked runtime.include must fail closed on --affected --files:\n{out}\n{err}"
        );
        assert!(err.contains("runtime-upload-symlink"), "{err}");
    }
}
