//! End-to-end 0.1.59 parity tests covering Greg's 5-item checklist on PR #3817:
//! - Item 1 (#3826): `pdd lint` non-`.git` / air-gapped folder fallback, `.gitignore` handling & `--no-git`
//! - Item 2 (#3827 & #3828): `pdd prove` `verify/*.sh` exclusion, unwired multi-part / `integration_exclude_parts`,
//!   multi-line Python `from ... import (...)`, cross-language subprocesses, and declared `verify.formal_targets`
//! - Item 3 (#3825): `pdd vector export` root help visibility, focused `--help` `pdd.formal-vectors.v1` schema docs,
//!   stateful 0-`$step` warning, and chain-aware `--split` `$step` preservation
//! - Item 4 (#3821 & #3823): offline `pdd lint` preflight parity (`interface-stale`, `integer_relation` AST,
//!   nested missing `story_path`) and `pdd test --screen --full-page` with axis-aligned SVG `<line>`
//! - Item 5 (#3829): `--maintenance-timeout` & `--fail-fast` parser, help, offline guard, and live loopback HTTP
//!   maintenance fail-fast/timeout verification.

#[path = "parity/mock_lint.rs"]
mod mock_lint;

use pdd_cli::{parse_argv, render_help};
use pdd_core::prompt_meta::prose_sha256;
use pdd_lint::vector_export::{export_formal_vectors, VectorExportOptions};
use pdd_prove::formal::inspect_formal_file_binding;
use serde_json::{json, Value};
use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

fn write_file(root: &Path, rel: &str, content: &str) {
    let abs = root.join(rel);
    if let Some(parent) = abs.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(abs, content).unwrap();
}

fn init_git(dir: &Path) {
    for args in [
        &["init", "-q", "-b", "main"][..],
        &["config", "user.email", "test@example.com"][..],
        &["config", "user.name", "Test User"][..],
    ] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(dir)
            .status()
            .unwrap()
            .success());
    }
}

fn commit_all(dir: &Path, msg: &str) {
    for args in [&["add", "-A"][..], &["commit", "-q", "-m", msg][..]] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(dir)
            .status()
            .unwrap()
            .success());
    }
}

fn pdd_bin() -> &'static str {
    env!("CARGO_BIN_EXE_pdd")
}

fn run_pdd(cwd: &Path, args: &[&str], extra_env: &[(&str, &str)]) -> (i32, String, String) {
    let mut cmd = Command::new(pdd_bin());
    cmd.args(args)
        .current_dir(cwd)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env_remove("GH_TOKEN")
        .env_remove("PDD_RUNTIME_TOKEN");
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    let out = cmd.output().unwrap();
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn spawn_http_server<F>(handler: F) -> (String, Arc<AtomicBool>, thread::JoinHandle<()>)
where
    F: Fn(&str, &mut TcpStream) + Send + Sync + 'static,
{
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    listener.set_nonblocking(true).unwrap();
    let stop = Arc::new(AtomicBool::new(false));
    let stop_bg = Arc::clone(&stop);
    let handler = Arc::new(handler);
    let handle = thread::spawn(move || {
        while !stop_bg.load(Ordering::Relaxed) {
            match listener.accept() {
                Ok((mut stream, _)) => {
                    let _ = stream.set_nonblocking(false);
                    let _ = stream.set_read_timeout(Some(Duration::from_secs(3)));
                    let mut buf = Vec::new();
                    let mut tmp = [0u8; 4096];
                    let mut header_end = None;
                    let mut content_len = 0usize;
                    loop {
                        match stream.read(&mut tmp) {
                            Ok(0) | Err(_) => break,
                            Ok(n) => {
                                buf.extend_from_slice(&tmp[..n]);
                                if header_end.is_none() {
                                    if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n")
                                    {
                                        header_end = Some(pos + 4);
                                        let hdr = String::from_utf8_lossy(&buf[..pos]);
                                        for line in hdr.lines() {
                                            if let Some((k, v)) = line.split_once(':') {
                                                if k.eq_ignore_ascii_case("content-length") {
                                                    content_len = v.trim().parse().unwrap_or(0);
                                                }
                                            }
                                        }
                                    }
                                }
                                if let Some(he) = header_end {
                                    if buf.len() >= he + content_len {
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    let req = String::from_utf8_lossy(&buf).into_owned();
                    handler(&req, &mut stream);
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(10));
                }
                Err(_) => break,
            }
        }
    });
    (format!("http://{addr}"), stop, handle)
}

fn send_http(stream: &mut TcpStream, status: &str, content_type: &str, body: &str) {
    let resp = format!(
        "HTTP/1.1 {status}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
        body.len()
    );
    let _ = stream.write_all(resp.as_bytes());
    let _ = stream.flush();
}

// ---------------------------------------------------------------------------
// Item 1 (#3826): non-.git / air-gapped folder fallback & --no-git
// ---------------------------------------------------------------------------

#[test]
fn item1_3826_lint_non_git_fallback_gitignore_and_no_git_guards() {
    let tmp = tempdir().unwrap();
    let dir = fs::canonicalize(tmp.path()).unwrap();

    write_file(&dir, ".gitignore", "ignored_dir/\n");
    write_file(
        &dir,
        "prompts/calc.prompt.md",
        "# Calc\n\nAdds two integers.\n\n## Dependencies\nNone.\n",
    );
    write_file(
        &dir,
        "user_stories/calc.md",
        "# Calc\n\nAs a user, I want to add numbers.\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n",
    );
    // Ignored directories must not pollute offline lint.
    write_file(
        &dir,
        "ignored_dir/prompts/bad.prompt.md",
        "# Bad\n\n## Dependencies\n- [missing](./nope.prompt.md)\n",
    );
    write_file(
        &dir,
        "node_modules/pkg/prompts/bad.prompt.md",
        "# Bad\n\n## Dependencies\n- [missing](./nope.prompt.md)\n",
    );

    let (code, stdout, stderr) = run_pdd(&dir, &["lint", "--json"], &[]);
    assert_eq!(
        code, 0,
        "expected exit 0 outside git: out={stdout} err={stderr}"
    );
    let rep: Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(rep["ok"], Value::Bool(true));

    // Real broken prompt outside Git must still fail with exit 1.
    write_file(
        &dir,
        "prompts/broken.prompt.md",
        "# Broken\n\n## Dependencies\n- [missing](./missing.prompt.md)\n",
    );
    let (code2, stdout2, _) = run_pdd(&dir, &["lint", "--json"], &[]);
    assert_eq!(
        code2, 1,
        "expected exit 1 on broken link outside git: {stdout2}"
    );
    assert!(stdout2.contains("missing.prompt.md"), "{stdout2}");

    fs::remove_file(dir.join("prompts/broken.prompt.md")).unwrap();
    let (code3, _, err3) = run_pdd(&dir, &["lint", "--no-git", "--json"], &[]);
    assert_eq!(code3, 0, "explicit --no-git must succeed: {err3}");

    let (code_diff, _, err_diff) = run_pdd(&dir, &["lint", "--no-git", "--diff"], &[]);
    assert_eq!(code_diff, 2);
    assert!(
        err_diff.contains("--no-git") && err_diff.contains("--diff"),
        "{err_diff}"
    );

    let (code_rem, _, err_rem) = run_pdd(&dir, &["lint", "--remote", "--no-git"], &[]);
    assert_eq!(code_rem, 2);
    assert!(err_rem.contains("--no-git"), "{err_rem}");
}

// ---------------------------------------------------------------------------
// Item 2 (#3827 & #3828): verify/*.sh exclusion, unwired multi-part, Python
// multi-line imports, cross-language subprocess & declared formal_targets
// ---------------------------------------------------------------------------

#[test]
fn item2_3827_prove_excludes_verify_scripts_and_honors_unwired_and_excluded_parts() {
    let tmp = tempdir().unwrap();
    let repo = fs::canonicalize(tmp.path()).unwrap();
    init_git(&repo);

    write_file(
        &repo,
        "product/plan.md",
        "# Product Plan\n\n## Parts\n| Part | Folder |\n| --- | --- |\n| runtime | runtime |\n| web | web |\n| api | api |\n\n## Boundaries\n| From | To | Contract |\n| --- | --- | --- |\n| web | api | HTTP API |\n",
    );
    write_file(&repo, "runtime/src/engine.sh", "#!/bin/sh\necho 42\n");
    write_file(&repo, "web/src/app.sh", "#!/bin/sh\necho ui\n");
    write_file(&repo, "api/src/srv.sh", "#!/bin/sh\necho api\n");
    write_file(&repo, "verify/check.sh", "#!/bin/sh\nexit 0\n");
    write_file(&repo, "verify/helper.sh", "#!/bin/sh\nexit 0\n");
    write_file(&repo, "test/run.sh", "#!/bin/sh\nexit 0\n");
    write_file(
        &repo,
        "pdd.json",
        r#"{
  "verify": {
    "test": "sh test/run.sh",
    "paths": [
      { "id": "runtime-unit", "name": "Runtime unit", "when": ["runtime/**"], "run": "sh verify/check.sh" },
      { "id": "web-api-int", "name": "Web+API integration", "scope": "integration", "when": ["web/**", "api/**"], "run": "sh verify/check.sh" }
    ]
  }
}
"#,
    );
    commit_all(&repo, "base");

    // Edit unwired `runtime` + unreferenced `verify/helper.sh`: prove must succeed and exclude verify/helper.sh.
    write_file(&repo, "runtime/src/engine.sh", "#!/bin/sh\necho 43\n");
    write_file(&repo, "verify/helper.sh", "#!/bin/sh\n# tweak\nexit 0\n");

    let (code, stdout, stderr) = run_pdd(&repo, &["prove", "--base", "main", "--json"], &[]);
    assert_eq!(code, 0, "expected Proved: out={stdout} err={stderr}");
    let doc: Value = serde_json::from_str(&stdout).unwrap();
    let surfaces = doc["changedSurfaces"].as_array().unwrap();
    assert!(
        !surfaces
            .iter()
            .any(|s| s.as_str() == Some("verify/helper.sh")),
        "verify/helper.sh leaked into changedSurfaces: {surfaces:?}"
    );
    assert_eq!(doc["notProvedReasons"].as_array().unwrap().len(), 0);

    // Wired part `web` without integration recipe fails closed (exit 3)...
    write_file(
        &repo,
        "pdd.json",
        r#"{
  "verify": {
    "test": "sh test/run.sh",
    "paths": [
      { "id": "web-unit", "name": "Web unit", "when": ["web/**"], "run": "sh verify/check.sh" }
    ]
  }
}
"#,
    );
    commit_all(&repo, "no-int");
    write_file(&repo, "web/src/app.sh", "#!/bin/sh\necho ui2\n");
    let (code_wired, stdout_wired, _) = run_pdd(&repo, &["prove", "--base", "HEAD", "--json"], &[]);
    assert_eq!(
        code_wired, 3,
        "expected Not proved for wired part: {stdout_wired}"
    );

    // ...until `verify.integration_exclude_parts: ["web"]` is trusted on base.
    write_file(
        &repo,
        "pdd.json",
        r#"{
  "verify": {
    "test": "sh test/run.sh",
    "integration_exclude_parts": ["web"],
    "paths": [
      { "id": "web-unit", "name": "Web unit", "when": ["web/**"], "run": "sh verify/check.sh" }
    ]
  }
}
"#,
    );
    commit_all(&repo, "exclude-web");
    write_file(&repo, "web/src/app.sh", "#!/bin/sh\necho ui3\n");
    let (code_excl, stdout_excl, stderr_excl) =
        run_pdd(&repo, &["prove", "--base", "HEAD", "--json"], &[]);
    assert_eq!(
        code_excl, 0,
        "expected Proved when excluded: out={stdout_excl} err={stderr_excl}"
    );
}

#[test]
fn item2_3828_formal_multiline_python_subprocess_and_declared_targets() {
    let tmp = tempdir().unwrap();
    let repo = fs::canonicalize(tmp.path()).unwrap();

    write_file(&repo, "src/calc/__init__.py", "");
    write_file(
        &repo,
        "src/calc/core.py",
        "def add(a, b):\n    return a + b\n",
    );
    write_file(
        &repo,
        "tests/test_multiline_formal.py",
        "from calc.core import (\n    add,\n)\n\ndef test_comm():\n    assert add(1, 2) == add(2, 1)\n",
    );
    write_file(
        &repo,
        "tests/test_backslash_formal.py",
        "from calc.core import \\\n    add\ndef test_id():\n    assert add(0, 5) == 5\n",
    );
    write_file(
        &repo,
        "tests/cross_lang.formal.test.mjs",
        "import { spawnSync } from 'node:child_process';\nspawnSync('python3', ['src/calc/core.py']);\n",
    );
    write_file(
        &repo,
        "tests/declared_only.formal.test.mjs",
        "// bound via verify.formal_targets\nconsole.log('ok');\n",
    );
    write_file(
        &repo,
        "pdd.json",
        r#"{ "verify": { "formal_targets": ["src/calc/core.py"] } }"#,
    );

    let all_files: Vec<String> = [
        "src/calc/__init__.py",
        "src/calc/core.py",
        "tests/test_multiline_formal.py",
        "tests/test_backslash_formal.py",
        "tests/cross_lang.formal.test.mjs",
        "tests/declared_only.formal.test.mjs",
    ]
    .iter()
    .map(|s| (*s).to_string())
    .collect();

    for f in [
        "tests/test_multiline_formal.py",
        "tests/test_backslash_formal.py",
        "tests/cross_lang.formal.test.mjs",
    ] {
        let b = inspect_formal_file_binding(&repo, f, &[], Some(&all_files));
        assert!(b.code_bound, "expected code_bound for {f}: {b:?}");
        assert!(
            b.imported_production_modules
                .contains(&"src/calc/core.py".to_string()),
            "missing src/calc/core.py for {f}: {:?}",
            b.imported_production_modules
        );
    }

    // `verify.formal_targets` is not binding evidence: a file with no import or subprocess
    // reference to production code stays a spec model (#3861).
    let b_decl = inspect_formal_file_binding(
        &repo,
        "tests/declared_only.formal.test.mjs",
        &[],
        Some(&all_files),
    );
    assert!(!b_decl.code_bound, "{b_decl:?}");
    assert!(b_decl.imported_production_modules.is_empty());
}

// ---------------------------------------------------------------------------
// Item 3 (#3825): vector export --help schema docs, visibility, $step chains
// ---------------------------------------------------------------------------

#[test]
fn item3_3825_vector_export_help_visibility_and_step_chain_preservation() {
    let root_help = render_help(&[], "/pkg");
    assert!(
        root_help.contains("pdd vector export"),
        "root help missing pdd vector export"
    );

    let vec_help = render_help(&["vector".to_string(), "export".to_string()], "/pkg");
    assert!(vec_help.contains("pdd.formal-vectors.v1"), "{vec_help}");
    assert!(vec_help.contains("initial_world"), "{vec_help}");
    assert!(vec_help.contains("$step"), "{vec_help}");
    for line in vec_help.lines() {
        assert!(
            line.len() <= 80,
            "line exceeds 80 cols ({}): {line}",
            line.len()
        );
    }

    let story_src = "# Cart\n\n## Acceptance criteria\n\n1. Cart tracks items.\n";

    // 1) Stateful spec with 0 $step refs warns non-blocking.
    let warn_doc = json!({
        "schema_version": "pdd.formal-vectors.v1",
        "kind": "stateful",
        "story_path": "user_stories/cart.md",
        "entry_path": "prompts/cart.prompt.md",
        "cases": [
            { "id": "s1", "op": "add", "input": { "qty": 1 }, "expect": { "/ok": true } },
            { "id": "s2", "op": "add", "input": { "qty": 2 }, "expect": { "/ok": true } }
        ]
    });
    let warn_res = export_formal_vectors(
        &warn_doc,
        &VectorExportOptions {
            story_source: Some(story_src),
            ..Default::default()
        },
    )
    .expect("stateful warning export should succeed");
    assert!(
        warn_res.warnings().iter().any(|w| w.contains("$step")),
        "expected $step warning, got: {:?}",
        warn_res.warnings()
    );

    // 2) 18 cases with $step ref s16 -> s15 split at max_steps=15 keeps s15 & s16 together.
    let cases: Vec<Value> = (1..=18)
        .map(|i| {
            let input = if i == 16 {
                json!({ "prev": { "$step": "s15#/id" } })
            } else {
                json!({ "n": i })
            };
            json!({ "id": format!("s{i}"), "op": "step_op", "input": input, "expect": { "/ok": true } })
        })
        .collect();
    let split_doc = json!({
        "schema_version": "pdd.formal-vectors.v1",
        "story_path": "user_stories/cart.md",
        "entry_path": "prompts/cart.prompt.md",
        "cases": cases
    });
    let split_res = export_formal_vectors(
        &split_doc,
        &VectorExportOptions {
            output_base_path: "tests/cart.json",
            split: true,
            max_steps: 15,
            story_source: Some(story_src),
            ..Default::default()
        },
    )
    .expect("chain-aware split should succeed");
    assert_eq!(split_res.files().len(), 2);
    let chunk_s16 = split_res
        .files()
        .iter()
        .find(|f| {
            f.doc()["steps"]
                .as_array()
                .unwrap()
                .iter()
                .any(|s| s["id"] == "s16")
        })
        .expect("chunk containing s16");
    assert!(chunk_s16.doc()["steps"]
        .as_array()
        .unwrap()
        .iter()
        .any(|s| s["id"] == "s15"));

    // 3) Connected $step chain exceeding max_steps fails closed with step-chain-exceeds-max-steps.
    let long_cases: Vec<Value> = (1..=5)
        .map(|i| {
            let input = if i == 1 {
                json!({ "n": 1 })
            } else {
                json!({ "prev": { "$step": format!("c{}#/v", i - 1) } })
            };
            json!({ "id": format!("c{i}"), "op": "step_op", "input": input, "expect": { "/ok": true } })
        })
        .collect();
    let long_doc = json!({
        "schema_version": "pdd.formal-vectors.v1",
        "story_path": "user_stories/cart.md",
        "entry_path": "prompts/cart.prompt.md",
        "cases": long_cases
    });
    let err = export_formal_vectors(
        &long_doc,
        &VectorExportOptions {
            output_base_path: "tests/cart.json",
            split: true,
            max_steps: 3,
            story_source: Some(story_src),
            ..Default::default()
        },
    )
    .expect_err("oversized $step chain must fail closed");
    assert_eq!(err.code(), "step-chain-exceeds-max-steps");
}

// ---------------------------------------------------------------------------
// Item 4 (#3821 & #3823): offline lint preflight parity & --screen --full-page
// ---------------------------------------------------------------------------

#[test]
fn lint_refuses_invalid_workspace_policy() {
    let tmp = tempdir().unwrap();
    let dir = fs::canonicalize(tmp.path()).unwrap();
    init_git(&dir);
    write_file(&dir, "prompts/hello.prompt.md", "# Hello\n\nSay hello.\n");
    for (policy, expected) in [
        ("{invalid", 2),
        (r#"{"allowed_paths":"prompts/"}"#, 2),
        (r#"{"allowed_paths":["prompts/"]}"#, 0),
    ] {
        write_file(&dir, "pdd-workspace.json", policy);
        let (code, out, err) = run_pdd(&dir, &["lint"], &[]);
        assert_eq!(code, expected, "{out}\n{err}");
        if expected == 2 {
            assert!(err.contains("workspace-config-invalid"), "{err}");
            for args in [&["lint", "--json"][..], &["lint", "--local", "--json"][..]] {
                let (json_code, json_out, json_err) = run_pdd(&dir, args, &[]);
                assert_eq!(json_code, 2, "{json_out}\n{json_err}");
                let want_err = if args.contains(&"--local") {
                    "Note: --local is deprecated; plain 'pdd lint' is offline by default.\n"
                } else {
                    ""
                };
                assert_eq!(json_err, want_err, "{json_err}");
                let doc: Value = serde_json::from_str(&json_out).expect("lint failure JSON");
                assert_eq!(doc["schema_version"], "pdd.local-lint.v1");
                assert_eq!(doc["exit_code"], 2);
                assert_eq!(doc["ok"], false);
                assert!(doc["problems"][0]
                    .as_str()
                    .unwrap()
                    .contains("workspace-config-invalid"));
            }
        }
    }
}

#[test]
fn item4_3821_offline_lint_catches_interface_stale_integer_relation_and_nested_story() {
    let tmp = tempdir().unwrap();
    let dir = fs::canonicalize(tmp.path()).unwrap();

    let make_prompt = |sha: &str| {
        format!(
            "# Invoice\n\nComputes exact integer totals.\n\n## Dependencies\nNone.\n\n<details><summary>Runtime interface</summary>\n\n```json\n{}\n```\n</details>\n",
            serde_json::to_string_pretty(&json!({
                "status": "draft",
                "prose_sha256": sha,
                "entries": [{
                    "operation": "calc",
                    "input_schema": { "type": "object", "properties": {}, "required": [], "additionalProperties": false },
                    "result_schema": {
                        "type": "object",
                        "properties": { "ok": { "type": "boolean" }, "subtotal": { "type": "integer" }, "total": { "type": "integer" } },
                        "required": ["ok", "subtotal", "total"],
                        "additionalProperties": false
                    },
                    "errors": []
                }],
                "calls": [],
                "resources": [],
                "limits": { "max_steps": 1, "max_model_calls": 1 }
            }))
            .unwrap()
        )
    };
    let real_sha = prose_sha256(&make_prompt(&"0".repeat(64)));

    write_file(
        &dir,
        "prompts/invoice.prompt.md",
        &make_prompt(&"a".repeat(64)),
    );
    write_file(
        &dir,
        "user_stories/invoice.md",
        "# Invoice\n\n## Acceptance criteria\n\n1. Total equals subtotal + 1.\n",
    );
    let mut compiled_invoice = json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "story_path": "user_stories/invoice.md",
        "criteria": [{ "id": "AC1", "text": "Total equals subtotal + 1." }],
        "initial_world": {},
        "steps": [{
            "step_id": "s1",
            "entry_path": "prompts/invoice.prompt.md",
            "operation": "calc",
            "input": {},
            "checks": [{
                "criterion_id": "AC1",
                "target": "result",
                "path": "",
                "op": "integer_relation",
                "value": {
                    "compare": "eq",
                    "left": { "sum": [{ "field": "subtotal" }, { "integer": 1 }] },
                    "right": { "field": "/total" }
                }
            }]
        }]
    });
    write_file(&dir, "tests/invoice.json", &compiled_invoice.to_string());
    write_file(
        &dir,
        "runtime/user_stories/nested.md",
        "# Nested\n\n## Acceptance criteria\n\n1. Works.\n",
    );
    write_file(
        &dir,
        "runtime/tests/nested.json",
        &serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "criteria": [{ "id": "AC1", "text": "Works." }],
            "initial_world": {},
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/invoice.prompt.md",
                "operation": "calc",
                "input": {},
                "checks": [{ "criterion_id": "AC1", "target": "result", "path": "/ok", "op": "equals", "value": true }]
            }]
        }))
        .unwrap(),
    );
    // Short JSON infers its Story. Its invalid relation must be refused by the compiler.
    write_file(
        &dir,
        "runtime/user_stories/nested_short.md",
        "# Nested Short\n\n## Acceptance criteria\n\n1. Short works.\n",
    );
    write_file(
        &dir,
        "runtime/tests/nested_short.json",
        &serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/invoice.prompt.md",
            "steps": [{
                "id": "s1",
                "op": "calc",
                "input": {},
                "checks": [["AC1", "result", "", "integer_relation", {
                    "compare": "eq",
                    "left": { "sum": [{ "field": "subtotal" }, { "integer": 1 }] },
                    "right": { "field": "/total" }
                }]]
            }]
        }))
        .unwrap(),
    );

    let (code_bad, out_bad, err_bad) = run_pdd(&dir, &["lint", "--json"], &[]);
    assert_eq!(code_bad, 1, "expected exit 1: out={out_bad} err={err_bad}");
    let bad_doc: Value = serde_json::from_str(out_bad.trim()).unwrap();
    let problems = bad_doc.get("problems").and_then(Value::as_array).unwrap();
    assert!(out_bad.contains("interface-stale"), "{out_bad}");
    assert!(out_bad.contains("integer_relation"), "{out_bad}");
    assert!(
        problems.iter().any(|p| {
            p.as_str().is_some_and(|s| {
                s.contains("runtime/tests/nested.json") && s.contains("pdd-no-story")
            })
        }),
        "missing compiled pdd-no-story: {problems:?}"
    );
    let findings = bad_doc["findings"].as_array().unwrap();
    assert!(!findings
        .iter()
        .any(|f| f["path"] == "runtime/tests/nested_short.json" && f["code"] == "pdd-no-story"));

    for path in ["tests/invoice.json", "runtime/tests/nested_short.json"] {
        assert!(
            findings.iter().any(|f| {
                f["path"] == path
                    && f["code"] == "compact-scenario-compile"
                    && f["message"]
                        .as_str()
                        .is_some_and(|message| message.contains("integer_relation"))
            }),
            "missing integer_relation refusal for {path}: {findings:?}"
        );
    }

    // Correcting each input clears the lint errors.
    compiled_invoice["steps"][0]["checks"][0]["value"]["left"]["sum"] =
        json!([{ "field": "/subtotal" }, { "integer": "1" }]);
    write_file(&dir, "tests/invoice.json", &compiled_invoice.to_string());
    write_file(&dir, "prompts/invoice.prompt.md", &make_prompt(&real_sha));
    write_file(
        &dir,
        "runtime/tests/nested.json",
        &serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "runtime/user_stories/nested.md",
            "criteria": [{ "id": "AC1", "text": "Works." }],
            "initial_world": {},
            "steps": [{
                "step_id": "s1",
                "entry_path": "prompts/invoice.prompt.md",
                "operation": "calc",
                "input": {},
                "checks": [{ "criterion_id": "AC1", "target": "result", "path": "/ok", "op": "equals", "value": true }]
            }]
        }))
        .unwrap(),
    );
    write_file(
        &dir,
        "runtime/tests/nested_short.json",
        &serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/invoice.prompt.md",
            "steps": [{
                "id": "s1",
                "op": "calc",
                "input": {},
                "checks": [["AC1", "result", "/ok", "=", true]]
            }]
        }))
        .unwrap(),
    );

    let (code_ok, out_ok, err_ok) = run_pdd(&dir, &["lint", "--json"], &[]);
    assert_eq!(
        code_ok, 0,
        "expected exit 0 after fixes: out={out_ok} err={err_ok}"
    );
}

#[test]
fn item4_3823_screen_full_page_and_svg_line_bounds() {
    let tmp = tempdir().unwrap();
    let dir = fs::canonicalize(tmp.path()).unwrap();

    // --full-page without --screen exits 2 before launching any browser.
    let (code_bad, _, err_bad) = run_pdd(&dir, &["test", "--full-page"], &[]);
    assert_eq!(code_bad, 2);
    assert!(err_bad.contains("--screen"), "{err_bad}");

    // Locate installed Chromium/Chrome if available.
    let chrome = [
        std::env::var("PDD_CHROME_PATH").ok(),
        Some("/usr/local/bin/chromium".to_string()),
        Some("/usr/bin/google-chrome".to_string()),
        Some("/usr/bin/chromium".to_string()),
        Some("/usr/bin/chromium-browser".to_string()),
        Some("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome".to_string()),
    ]
    .into_iter()
    .flatten()
    .find(|p| Path::new(p).is_file());
    let Some(chrome_path) = chrome else {
        let _ = writeln!(
            std::io::stderr().lock(),
            "SKIP #3823 browser checks: Chrome/Chromium unavailable (set PDD_CHROME_PATH)"
        );
        return;
    };

    write_file(
        &dir,
        "tall.ui.svg",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 400 1200\">\n  <rect id=\"header\" x=\"20\" y=\"20\" width=\"360\" height=\"80\" fill=\"#222\"/>\n  <text x=\"40\" y=\"65\" fill=\"#fff\">TOP</text>\n  <line id=\"divider\" x1=\"20\" y1=\"600\" x2=\"380\" y2=\"600\" stroke=\"#111\" stroke-width=\"4\"/>\n  <rect id=\"footer\" x=\"20\" y=\"1080\" width=\"360\" height=\"80\" fill=\"#222\"/>\n  <text x=\"40\" y=\"1125\" fill=\"#fff\">BOTTOM</text>\n</svg>\n",
    );
    let html = "<!doctype html><html><body style=\"margin:0;position:relative;width:400px;height:1200px;background:#fff\"><div id=\"header\" style=\"position:absolute;left:20px;top:20px;width:360px;height:80px;background:#222;color:#fff;padding:24px 20px;box-sizing:border-box\">TOP</div><svg style=\"position:absolute;left:0;top:0;width:400px;height:1200px;overflow:visible\" viewBox=\"0 0 400 1200\"><line id=\"divider\" x1=\"20\" y1=\"600\" x2=\"380\" y2=\"600\" stroke=\"#111\" stroke-width=\"4\"/></svg><div id=\"footer\" style=\"position:absolute;left:20px;top:1080px;width:360px;height:80px;background:#222;color:#fff;padding:24px 20px;box-sizing:border-box\">BOTTOM</div></body></html>";
    let long_html = include_str!("../../../test/fixtures/screen-compare/long-mobile.html");
    write_file(
        &dir,
        "long-mobile.ui.svg",
        include_str!("../../../test/fixtures/screen-compare/long-mobile.ui.svg"),
    );
    let (origin, stop, handle) = spawn_http_server(move |req, stream| {
        let page = if req.starts_with("GET /long ") {
            long_html
        } else {
            html
        };
        send_http(stream, "200 OK", "text/html; charset=utf-8", page);
    });

    let url = format!("{origin}/");
    let state_str = dir.to_string_lossy().into_owned();
    let (code_ok, out_ok, err_ok) = run_pdd(
        &dir,
        &[
            "test",
            "--screen",
            &url,
            "--drawing",
            "tall.ui.svg",
            "--full-page",
            "--json",
        ],
        &[
            ("PDD_CHROME_PATH", &chrome_path),
            ("PDD_RUNTIME_URL", "invalid-offline"),
            ("PDD_STATE_DIR", &state_str),
        ],
    );
    let (code_long, out_long, err_long) = run_pdd(
        &dir,
        &[
            "test",
            "--screen",
            &format!("{origin}/long"),
            "--drawing",
            "long-mobile.ui.svg",
            "--full-page",
            "--look",
            "--json",
        ],
        &[
            ("PDD_CHROME_PATH", &chrome_path),
            ("PDD_RUNTIME_URL", "invalid-offline"),
            ("PDD_STATE_DIR", &state_str),
        ],
    );
    stop.store(true, Ordering::Relaxed);
    let _ = handle.join();

    assert_eq!(
        code_ok, 0,
        "expected --full-page pass: out={out_ok} err={err_ok}"
    );
    let rep: Value = serde_json::from_str(&out_ok).unwrap();
    assert_eq!(rep["passed"], Value::Bool(true));
    let rows = rep["rows"].as_array().unwrap();
    assert!(rows
        .iter()
        .any(|r| r["part"] == "#divider" && r["status"] == "pass"));
    assert!(rows
        .iter()
        .any(|r| r["part"] == "#footer" && r["status"] == "pass"));

    let long_report: Value = serde_json::from_str(&out_long)
        .unwrap_or_else(|error| panic!("{error}: {out_long} {err_long}"));
    let long_rows = long_report["rows"].as_array().unwrap();
    let row_status =
        |part: &str| &long_rows.iter().find(|row| row["part"] == part).unwrap()["status"];
    assert_eq!(row_status("#header look"), "look", "{out_long}");
    assert_eq!(code_long, 1, "{out_long} {err_long}");
    assert_eq!(row_status("#footer"), "region", "{out_long}");
}

// ---------------------------------------------------------------------------
// Item 5 (#3829): --maintenance-timeout & --fail-fast CLI + loopback HTTP test
// ---------------------------------------------------------------------------

#[test]
fn item5_3829_maintenance_timeout_and_fail_fast_cli_and_live_loopback() {
    // 1) Parser acceptance and validation bounds
    let p_test = parse_argv(
        &[
            "test".into(),
            "--maintenance-timeout".into(),
            "30".into(),
            "--fail-fast".into(),
        ],
        |_| None,
    )
    .unwrap();
    assert_eq!(
        p_test
            .options
            .get("--maintenance-timeout")
            .and_then(|v| v.as_str()),
        Some("30")
    );
    assert!(p_test.options.contains_key("--fail-fast"));

    let p_zero = parse_argv(
        &["test".into(), "--maintenance-timeout".into(), "0".into()],
        |_| None,
    )
    .unwrap();
    assert_eq!(
        p_zero
            .options
            .get("--maintenance-timeout")
            .and_then(|v| v.as_str()),
        Some("0")
    );

    for bad in [
        &["test", "--maintenance-timeout", "-1"][..],
        &["test", "--maintenance-timeout", "86401"][..],
        &["test", "--maintenance-timeout", "abc"][..],
        &["test", "--fail-fast=yes"][..],
    ] {
        let argv: Vec<String> = bad.iter().map(|s| (*s).to_string()).collect();
        assert!(
            parse_argv(&argv, |_| None).is_err(),
            "expected error for {bad:?}"
        );
    }

    // 2) Help surface exposes both flags in --help --all
    let tmp = tempdir().unwrap();
    let dir = fs::canonicalize(tmp.path()).unwrap();
    for argv in [
        &["test", "--help", "--all"][..],
        &["lint", "--help", "--all"][..],
        &[".", "--help", "--all"][..],
    ] {
        let (code, out, err) = run_pdd(&dir, argv, &[]);
        assert_eq!(code, 0, "help failed for {argv:?}: {err}");
        assert!(
            out.contains("--maintenance-timeout"),
            "{argv:?} missing --maintenance-timeout"
        );
        assert!(out.contains("--fail-fast"), "{argv:?} missing --fail-fast");
    }

    // 3) Offline lint rejects --fail-fast and --maintenance-timeout with exit 2
    for argv in [
        &["lint", "--fail-fast"][..],
        &["lint", "--maintenance-timeout", "10"][..],
    ] {
        let (code, _, err) = run_pdd(&dir, argv, &[]);
        assert_eq!(code, 2, "expected exit 2 for {argv:?}");
        assert!(err.contains("--remote"), "{err}");
    }

    // 4) Live loopback REAL interpreter HTTP 200 maintenance payload -> --fail-fast, --maintenance-timeout,
    //    --json stdout, direct prompt flags, backoff, non-JSON 503, and mid-run POST 503 maintenance
    let repo_tmp = tempdir().unwrap();
    let repo = fs::canonicalize(repo_tmp.path()).unwrap();
    let state_tmp = tempdir().unwrap();
    let state_dir = fs::canonicalize(state_tmp.path()).unwrap();
    init_git(&repo);
    write_file(
        &repo,
        "prompts/calc.prompt.md",
        "# Calc\n\nAdds two numbers.\n\n## Dependencies\nNone.\n",
    );
    write_file(
        &repo,
        "prompts/cli_app.prompt.md",
        "# CliApp\n\nCommand-line CLI program reading argv and printing stdout.\n\n## Dependencies\nNone.\n",
    );
    write_file(
        &repo,
        "user_stories/calc.md",
        "# Calc\n\nAs a user, I want to add.\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n",
    );
    write_file(
        &repo,
        "tests/calc.json",
        r#"{
  "story_path": "user_stories/calc.md",
  "entry_path": "prompts/calc.prompt.md",
  "steps": [
    { "step_id": "s1", "operation": "add", "input": { "a": 2, "b": 3 }, "checks": [["AC1", "result", "/sum", "=", 5]] }
  ]
}
"#,
    );
    commit_all(&repo, "init");

    // 4a) Exact real interpreter wire format: HTTP 200 {"maintenance": {"until": "<future ISO>", "reason": "...", "retry_after": 30}}
    let cap_hits = Arc::new(AtomicUsize::new(0));
    let cap_hits_srv = Arc::clone(&cap_hits);
    let (origin, stop, handle) = spawn_http_server(move |req, stream| {
        if req.starts_with("GET /v1/version") {
            send_http(
                stream,
                "200 OK",
                "application/json",
                r#"{"version":"2.0.1","engine_sha":"aaaaaaaaaaaa"}"#,
            );
        } else if req.starts_with("GET /v1/capacity") {
            cap_hits_srv.fetch_add(1, Ordering::SeqCst);
            send_http(
                stream,
                "200 OK",
                "application/json",
                r#"{"maintenance":{"until":"2099-01-01T00:00:00Z","reason":"Deploying runtime update","retry_after":30},"features":["lazy-interfaces"]}"#,
            );
        } else {
            send_http(
                stream,
                "500 Internal Server Error",
                "application/json",
                r#"{"error":{"code":"unexpected","message":"should not have dispatched during maintenance"}}"#,
            );
        }
    });

    let home_tmp = tempdir().unwrap();
    let home_dir = fs::canonicalize(home_tmp.path()).unwrap();
    let home_str = home_dir.to_string_lossy().into_owned();
    let fake_bin = tempdir().unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let gh_shim = fake_bin.path().join("gh");
        fs::write(
            &gh_shim,
            "#!/bin/sh\nif [ \"$1\" = \"auth\" ] && [ \"$2\" = \"token\" ]; then echo test-token-123; exit 0; fi\nif [ \"$1\" = \"api\" ]; then echo 'testuser 4242'; exit 0; fi\nexit 0\n",
        )
        .unwrap();
        fs::set_permissions(&gh_shim, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let sys_path = std::env::var("PATH").unwrap_or_default();
    let path_str = format!("{}:{sys_path}", fake_bin.path().display());

    let state_str = state_dir.to_string_lossy().into_owned();
    let base_env = [
        ("HOME", home_str.as_str()),
        ("PATH", path_str.as_str()),
        ("PDD_RUNTIME_URL", origin.as_str()),
        ("PDD_STATE_DIR", state_str.as_str()),
    ];

    for argv in [
        &["test", "calc", "--fail-fast", "--json"][..],
        &["test", "calc", "--maintenance-timeout", "0", "--json"][..],
        &["lint", "--remote", "--fail-fast", "--json"][..],
    ] {
        let t0 = Instant::now();
        let (code, out, err) = run_pdd(&repo, argv, &base_env);
        let elapsed = t0.elapsed();
        assert!(
            elapsed < Duration::from_secs(3),
            "{argv:?} took too long ({elapsed:?}); should stop immediately on real 200 maintenance"
        );
        assert_eq!(
            code, 5,
            "expected exit 5 on maintenance for {argv:?}: out={out} err={err}"
        );
        let doc: Value = serde_json::from_str(out.trim()).unwrap_or_else(|e| {
            panic!("expected valid JSON on stdout for {argv:?}: {e}; out={out:?} err={err:?}")
        });
        assert_eq!(
            doc.get("exit_code").and_then(Value::as_i64),
            Some(5),
            "{doc}"
        );
        let reported_code = doc
            .get("code")
            .and_then(Value::as_str)
            .or_else(|| doc["rows"][0]["reason"].get("code").and_then(Value::as_str));
        assert_eq!(reported_code, Some("maintenance-timeout"), "{doc}");
        let maint = doc
            .get("maintenance")
            .and_then(Value::as_object)
            .expect("maintenance object");
        assert_eq!(
            maint.get("until").and_then(Value::as_str),
            Some("2099-01-01T00:00:00Z"),
            "{doc}"
        );
        assert_eq!(
            maint.get("reason").and_then(Value::as_str),
            Some("Deploying runtime update"),
            "{doc}"
        );
        assert_eq!(
            maint.get("retry_after").and_then(Value::as_u64),
            Some(3600),
            "{doc}"
        );
    }

    // 4b) Backoff proof: --maintenance-timeout 1 with retry_after: 30 must NOT hammer /v1/capacity every 500ms
    cap_hits.store(0, Ordering::SeqCst);
    let t_backoff = Instant::now();
    let (code_bo, out_bo, err_bo) = run_pdd(
        &repo,
        &["test", "calc", "--maintenance-timeout", "1", "--json"],
        &base_env,
    );
    let elapsed_bo = t_backoff.elapsed();
    let hits_bo = cap_hits.load(Ordering::SeqCst);
    assert_eq!(code_bo, 5, "out={out_bo} err={err_bo}");
    assert!(
        elapsed_bo >= Duration::from_millis(800) && elapsed_bo < Duration::from_secs(4),
        "expected ~1s wait, got {elapsed_bo:?}"
    );
    assert!(
        hits_bo <= 2,
        "expected <=2 /v1/capacity requests during 1s wait with retry_after=30, got {hits_bo}"
    );
    let bo_doc: Value = serde_json::from_str(out_bo.trim()).expect("valid json");
    let bo_code = bo_doc.get("code").and_then(Value::as_str).or_else(|| {
        bo_doc["rows"][0]["reason"]
            .get("code")
            .and_then(Value::as_str)
    });
    assert_eq!(bo_code, Some("maintenance-timeout"), "{bo_doc}");

    // 4c) Direct standalone prompt execution respects --fail-fast, --maintenance-timeout, and PDD_FAIL_FAST
    for argv in [
        &["prompts/calc.prompt.md", "--fail-fast"][..],
        &["prompts/calc.prompt.md", "--maintenance-timeout", "0"][..],
        &["prompts/cli_app.prompt.md", "--cli", "--fail-fast"][..],
    ] {
        let t0 = Instant::now();
        let (code, out, err) = run_pdd(&repo, argv, &base_env);
        assert!(
            t0.elapsed() < Duration::from_secs(3),
            "direct prompt {argv:?} hung instead of failing fast"
        );
        assert!(
            matches!(code, 4 | 5 | 125),
            "expected exit 4, 5, or 125 on direct prompt {argv:?}: code={code} out={out} err={err}"
        );
        assert!(
            err.contains("maintenance")
                || err.contains("--fail-fast")
                || err.contains("--maintenance-timeout"),
            "missing maintenance diagnostic for {argv:?}: {err}"
        );
    }
    let env_fail_fast = [
        ("HOME", home_str.as_str()),
        ("PATH", path_str.as_str()),
        ("PDD_RUNTIME_URL", origin.as_str()),
        ("PDD_STATE_DIR", state_str.as_str()),
        ("PDD_FAIL_FAST", "1"),
    ];
    let (code_env, _, err_env) = run_pdd(&repo, &["prompts/calc.prompt.md"], &env_fail_fast);
    assert!(
        code_env == 5 || code_env == 4,
        "PDD_FAIL_FAST ignored on direct prompt: code={code_env} err={err_env}"
    );

    stop.store(true, Ordering::Relaxed);
    let _ = handle.join();

    // 4d) Structured HTTP 503 maintenance on GET /v1/capacity
    let (origin_503, stop_503, handle_503) = spawn_http_server(|req, stream| {
        if req.starts_with("GET /v1/version") {
            send_http(
                stream,
                "200 OK",
                "application/json",
                r#"{"version":"2.0.1"}"#,
            );
        } else {
            send_http(
                stream,
                "503 Service Unavailable",
                "application/json",
                r#"{"state":"refused","dispatch":"not_started","job_created":false,"error":{"code":"maintenance","message":"Upstream proxy maintenance","details":{"until":"2099-01-01T00:00:00Z","reason":"Upstream proxy maintenance","retry_after":30}}}"#,
            );
        }
    });
    let env_503 = [
        ("HOME", home_str.as_str()),
        ("PATH", path_str.as_str()),
        ("PDD_RUNTIME_URL", origin_503.as_str()),
        ("PDD_STATE_DIR", state_str.as_str()),
    ];
    let (code_503, out_503, err_503) =
        run_pdd(&repo, &["test", "calc", "--fail-fast", "--json"], &env_503);
    assert_eq!(
        code_503, 5,
        "HTTP 503 maintenance missed: out={out_503} err={err_503}"
    );
    let doc_503: Value = serde_json::from_str(out_503.trim()).expect("valid json on 503");
    let code_503_str = doc_503.get("code").and_then(Value::as_str).or_else(|| {
        doc_503["rows"][0]["reason"]
            .get("code")
            .and_then(Value::as_str)
    });
    assert_eq!(code_503_str, Some("maintenance-timeout"), "{doc_503}");
    assert!(doc_503.get("maintenance").is_some(), "{doc_503}");
    stop_503.store(true, Ordering::Relaxed);
    let _ = handle_503.join();

    // 4e) Mid-run POST /v1/lint 503 maintenance reply (GET /v1/capacity healthy, POST returns 503 maintenance)
    let (origin_mid, stop_mid, handle_mid) = spawn_http_server(|req, stream| {
        if req.starts_with("GET /v1/version") {
            send_http(
                stream,
                "200 OK",
                "application/json",
                r#"{"version":"2.0.1"}"#,
            );
        } else if req.starts_with("GET /v1/capacity") {
            send_http(
                stream,
                "200 OK",
                "application/json",
                r#"{"maintenance":null,"features":["lazy-interfaces"]}"#,
            );
        } else {
            send_http(
                stream,
                "503 Service Unavailable",
                "application/json",
                r#"{"state":"refused","dispatch":"not_started","job_created":false,"error":{"code":"maintenance","message":"Mid-run maintenance","details":{"until":"2099-01-01T00:00:00Z","reason":"Mid-run deploy","retry_after":25}}}"#,
            );
        }
    });
    let env_mid = [
        ("HOME", home_str.as_str()),
        ("PATH", path_str.as_str()),
        ("PDD_RUNTIME_URL", origin_mid.as_str()),
        ("PDD_STATE_DIR", state_str.as_str()),
    ];
    let (code_mid, out_mid, err_mid) =
        run_pdd(&repo, &["test", "calc", "--fail-fast", "--json"], &env_mid);
    assert_eq!(
        code_mid, 5,
        "mid-run POST 503 maintenance missed: out={out_mid} err={err_mid}"
    );
    let doc_mid: Value = serde_json::from_str(out_mid.trim()).expect("valid json on mid-run 503");
    let code_mid_str = doc_mid.get("code").and_then(Value::as_str).or_else(|| {
        doc_mid["rows"][0]["reason"]
            .get("code")
            .and_then(Value::as_str)
    });
    assert_eq!(code_mid_str, Some("maintenance-timeout"), "{doc_mid}");
    assert_eq!(
        doc_mid
            .get("maintenance")
            .and_then(|m| m.get("reason"))
            .and_then(Value::as_str),
        Some("Mid-run deploy"),
        "{doc_mid}"
    );
    stop_mid.store(true, Ordering::Relaxed);
    let _ = handle_mid.join();

    // 4f) Mid-run POST /v1/check 503 maintenance reply (capacity healthy, lint passes, check returns 503 maintenance)
    let (origin_chk, stop_chk, handle_chk) = spawn_http_server(|req, stream| {
        if req.starts_with("GET /v1/version") {
            send_http(
                stream,
                "200 OK",
                "application/json",
                r#"{"version":"2.0.1"}"#,
            );
        } else if req.starts_with("GET /v1/capacity") {
            send_http(
                stream,
                "200 OK",
                "application/json",
                r#"{"maintenance":null,"features":["lazy-interfaces"]}"#,
            );
        } else if req.starts_with("POST /v1/lint") {
            let body_bytes = req
                .find("\r\n\r\n")
                .map(|p| &req.as_bytes()[p + 4..])
                .unwrap_or_default();
            let rid = req
                .find("\"requestId\":\"")
                .and_then(|p| {
                    let rest = &req[p + 13..];
                    Some(rest[..rest.find('"')?].to_string())
                })
                .unwrap_or_else(|| "aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa".to_string());
            let lint_body = mock_lint::passing_lint_job_from_body(&rid, body_bytes).to_string();
            send_http(stream, "200 OK", "application/json", &lint_body);
        } else {
            let rid = req
                .find("\"requestId\":\"")
                .and_then(|p| {
                    let rest = &req[p + 13..];
                    Some(rest[..rest.find('"')?].to_string())
                })
                .unwrap_or_else(|| "aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa".to_string());
            let body = format!(
                r#"{{"id":"{rid}","requestId":"{rid}","command":"check","state":"refused","dispatch":"not_started","job_created":false,"usage":{{"calls":0,"provider_calls":0,"accounting_complete":true}},"error":{{"code":"maintenance","message":"Mid-check maintenance","details":{{"until":"2099-01-01T00:00:00Z","reason":"Mid-check deploy","retry_after":20}}}}}}"#
            );
            send_http(stream, "503 Service Unavailable", "application/json", &body);
        }
    });
    let env_chk = [
        ("HOME", home_str.as_str()),
        ("PATH", path_str.as_str()),
        ("PDD_RUNTIME_URL", origin_chk.as_str()),
        ("PDD_STATE_DIR", state_str.as_str()),
    ];
    let (code_chk, out_chk, err_chk) = run_pdd(
        &repo,
        &["test", "calc", "--fresh", "--fail-fast", "--json"],
        &env_chk,
    );
    assert_eq!(
        code_chk, 5,
        "mid-run POST /v1/check 503 maintenance missed: out={out_chk} err={err_chk}"
    );
    let doc_chk: Value = serde_json::from_str(out_chk.trim()).expect("valid json on mid-check 503");
    let code_chk_str = doc_chk.get("code").and_then(Value::as_str).or_else(|| {
        doc_chk["rows"][0]["reason"]
            .get("code")
            .and_then(Value::as_str)
    });
    assert_eq!(code_chk_str, Some("maintenance-timeout"), "{doc_chk}");
    assert_eq!(
        doc_chk
            .get("maintenance")
            .and_then(|m| m.get("reason"))
            .and_then(Value::as_str),
        Some("Mid-check deploy"),
        "{doc_chk}"
    );
    stop_chk.store(true, Ordering::Relaxed);
    let _ = handle_chk.join();
}
