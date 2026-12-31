//! CLI parser, direct target resolution, and end-to-end `pdd` binary smoke tests
//! covering M1 + M2 + M3 commands.

#[path = "../parity/mock_lint.rs"]
mod mock_lint;
#[path = "../../../test-support/executable.rs"]
mod test_executable;

use pdd_cli::dispatch::{
    build_lint_remote_check_options, build_test_check_options, build_try_options,
    resolve_help_doc_paths, resolve_local_direct_target,
};
use pdd_cli::{parse_argv, render_completion, render_help, run_cli, RunCliOptions};
use pdd_runtime::exit_for;
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

fn init_git_repo(dir: &Path) {
    for args in [
        &["init", "-q"][..],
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

fn commit_all(dir: &Path) {
    for args in [&["add", "-A"][..], &["commit", "-q", "-m", "init"][..]] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(dir)
            .status()
            .unwrap()
            .success());
    }
}

fn write_demo_repo(root: &Path) {
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::create_dir_all(root.join("user_stories")).unwrap();
    fs::create_dir_all(root.join("tests/fixtures")).unwrap();

    fs::write(
        root.join("prompts/calc.prompt.md"),
        "# Calculator\n\nAdds two integers cleanly.\n",
    )
    .unwrap();
    fs::write(
        root.join("user_stories/calc.md"),
        "# Calc\n\nAs a developer, I want to add two integers so I get their sum.\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/calc.json"),
        r#"{
  "story_path": "user_stories/calc.md",
  "entry_path": "prompts/calc.prompt.md",
  "steps": [
    {
      "step_id": "s1",
      "operation": "add",
      "input": { "a": 2, "b": 3 },
      "checks": [["AC1", "result", "/sum", "=", 5]]
    }
  ]
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("tests/fixtures/sample.json"),
        r#"{"fixture":true}"#,
    )
    .unwrap();
}

#[test]
fn parser_recognizes_core_routes_and_rejects_removed_commands() {
    let plan = parse_argv(&["test".to_string(), "--fresh".to_string()], |_| None).unwrap();
    assert_eq!(plan.local, "runtime-check");
    assert!(plan.options.contains_key("--fresh"));

    let mcp_plan = parse_argv(&["mcp".to_string()], |_| None).unwrap();
    assert_eq!(mcp_plan.local, "mcp");

    let jobs_plan = parse_argv(&["jobs".to_string()], |_| None).unwrap();
    assert_eq!(jobs_plan.local, "runtime-jobs");

    for removed in ["workflow", "approve"] {
        let err = parse_argv(&[removed.to_string()], |_| None).unwrap_err();
        assert_eq!(err.exit_code, 2);
        assert!(err.message.contains("was removed"));
    }
    for unknown in ["check", "try", "sim", "simulate"] {
        let err = parse_argv(&[unknown.to_string()], |_| None).unwrap_err();
        assert_eq!(err.exit_code, 2);
        assert_eq!(
            err.message,
            format!("Unknown command \"{unknown}\". Run pdd --help to see the commands.")
        );
        assert!(!err.message.contains("was removed"));
    }

    assert!(render_help(&[], "/pkg").contains("pdd test"));
    assert!(render_completion("bash").unwrap().contains("_pdd_complete"));
    assert!(render_completion("zsh").unwrap().contains("#compdef pdd"));
}

#[test]
fn resolve_local_direct_target_handles_stories_prompts_and_ignores_fixtures() {
    let tmp = tempdir().unwrap();
    init_git_repo(tmp.path());
    write_demo_repo(tmp.path());

    let story = resolve_local_direct_target("calc", tmp.path()).expect("story slug");
    assert_eq!(story.kind, "story");

    let scenario = resolve_local_direct_target("tests/calc.json", tmp.path()).expect("scenario");
    assert_eq!(scenario.kind, "story");

    // Fixture JSON inside tests/fixtures/ must NOT resolve as a Story target.
    assert!(resolve_local_direct_target("tests/fixtures/sample.json", tmp.path()).is_none());

    // Unique prompt stem resolves when no matching Story has the same stem.
    fs::write(
        tmp.path().join("prompts/solo_tool.prompt.md"),
        "# Solo Tool\n\nDoes one thing.\n",
    )
    .unwrap();
    let prompt = resolve_local_direct_target("solo_tool", tmp.path()).expect("prompt stem");
    assert_eq!(prompt.kind, "prompt");
    assert_eq!(prompt.operand, "prompts/solo_tool.prompt.md");
}

#[test]
fn test_help_exit_rows_match_runtime_outcomes() {
    let output = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(["test", "--help"])
        .output()
        .unwrap();
    assert!(output.status.success());
    let help = String::from_utf8(output.stdout).unwrap();

    for state in ["unknown", "refused", "not run"] {
        let code = exit_for(state);
        let description = help
            .lines()
            .filter_map(|line| line.trim_start().split_once(char::is_whitespace))
            .find(|(number, _)| number.parse::<i32>().ok() == Some(code))
            .map(|(_, description)| description.to_ascii_lowercase());
        assert!(
            description.is_some_and(|description| description.contains(state)),
            "exit {code} should describe {state}"
        );
    }
}

#[test]
fn cli_binary_version_help_and_m1_m2_m3_offline_commands() {
    let tmp = tempdir().unwrap();
    let state_dir = tempdir().unwrap();
    let home_dir = tempdir().unwrap();
    init_git_repo(tmp.path());
    write_demo_repo(tmp.path());
    commit_all(tmp.path());

    let pdd_bin = env!("CARGO_BIN_EXE_pdd");

    // --version prints 0.1.57
    let ver = Command::new(pdd_bin)
        .arg("--version")
        .current_dir(tmp.path())
        .env("HOME", home_dir.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    assert_eq!(ver.status.code(), Some(0));
    assert_eq!(
        String::from_utf8_lossy(&ver.stdout).trim(),
        env!("CARGO_PKG_VERSION")
    );

    // --help exits 0
    let help = Command::new(pdd_bin)
        .arg("--help")
        .current_dir(tmp.path())
        .output()
        .unwrap();
    assert_eq!(help.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&help.stdout).contains("Core PDD workflow"));

    // pdd init, status --json, files --json, lint --emit-v1, test --files --json, jobs
    for args in [
        &["init"][..],
        &["status", "--json"][..],
        &["status", "--files", "--json"][..],
        &["lint", "--json"][..],
        &["test", "--files", "--json"][..],
        &["test", "--explain-bindings", "--json"][..],
        &["jobs"][..],
        &["accounts", "--help"][..],
        &["accounts", "status", "--json"][..],
    ] {
        let out = Command::new(pdd_bin)
            .args(args)
            .current_dir(tmp.path())
            .env("HOME", home_dir.path())
            .env("PDD_STATE_DIR", state_dir.path())
            .envs(mock_lint::HOSTED_TEST_ENV)
            .output()
            .unwrap();
        assert_eq!(
            out.status.code(),
            Some(0),
            "command {:?} failed: stderr={}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
    }

    for (args, expected) in [
        (
            &["accounts", "auto", "status"][..],
            "pdd accounts auto was removed",
        ),
        (
            &["accounts", "sync", "--quiet"][..],
            "pdd accounts sync was removed",
        ),
        (&["accounts", "codex"][..], "pdd accounts codex was removed"),
    ] {
        let out = Command::new(pdd_bin)
            .args(args)
            .current_dir(tmp.path())
            .env("HOME", home_dir.path())
            .env("PDD_STATE_DIR", state_dir.path())
            .envs(mock_lint::HOSTED_TEST_ENV)
            .output()
            .unwrap();
        assert_eq!(
            out.status.code(),
            Some(2),
            "removed command {:?} should exit 2: stdout={} stderr={}",
            args,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains(expected),
            "removed command {:?} missing hint {:?}: {}",
            args,
            expected,
            stderr
        );
    }

    // Verify -VV hits /v1/version when PDD_RUNTIME_URL & gh/token mock is absent -> graceful unknown.
    let vv = Command::new(pdd_bin)
        .arg("-VV")
        .current_dir(tmp.path())
        .env("HOME", home_dir.path())
        .env("PDD_RUNTIME_URL", "http://127.0.0.1:1")
        .output()
        .unwrap();
    assert_eq!(vv.status.code(), Some(0));
    let vv_out = String::from_utf8_lossy(&vv.stdout);
    assert!(vv_out.contains(&format!("PDD CLI: {}", env!("CARGO_PKG_VERSION"))));
    assert!(vv_out.contains("PDD interpreter: unknown"));

    // Verify pdd mcp responds to initialize + tools/list cleanly over real stdio pipes!
    let mut child = Command::new(pdd_bin)
        .arg("mcp")
        .envs(mock_lint::HOSTED_TEST_ENV)
        .current_dir(tmp.path())
        .env("HOME", home_dir.path())
        .env("PDD_STATE_DIR", state_dir.path())
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    {
        let mut stdin = child.stdin.take().unwrap();
        writeln!(
            stdin,
            r#"{{"jsonrpc":"2.0","id":1,"method":"initialize","params":{{"protocolVersion":"2024-11-05","capabilities":{{}},"clientInfo":{{"name":"pdd-test","version":"1.0"}}}}}}"#
        )
        .unwrap();
        writeln!(stdin, r#"{{"jsonrpc":"2.0","id":2,"method":"tools/list"}}"#).unwrap();
        writeln!(
            stdin,
            r#"{{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{{"name":"try_state","arguments":{{}}}}}}"#
        )
        .unwrap();
        writeln!(
            stdin,
            r#"{{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{{"name":"pdd_billing_auto_reload_set","arguments":{{"enabled":true}}}}}}"#
        )
        .unwrap();
    }
    let out = child.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let lines: Vec<Value> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(|l| serde_json::from_str::<Value>(l).unwrap())
        .collect();
    assert_eq!(lines.len(), 4);
    assert_eq!(lines[0]["result"]["serverInfo"]["name"], "pdd-try");
    let names: Vec<&str> = lines[1]["result"]["tools"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| t["name"].as_str().unwrap())
        .collect();
    assert_eq!(
        names,
        vec![
            "try_open",
            "try_state",
            "try_run",
            "try_observe",
            "try_check",
            "try_save_case",
            "pdd_billing_status",
            "pdd_billing_packs",
            "pdd_billing_history",
            "pdd_billing_receipt",
            "pdd_billing_claim_starter",
            "pdd_billing_checkout",
            "pdd_billing_setup_card",
            "pdd_accounts_list",
            "pdd_access_status",
        ]
    );
    // Downstream try_* tool call is forwarded cleanly (does not return -32601 unknown tool).
    assert_ne!(
        lines[2]
            .get("error")
            .and_then(|e| e.get("code"))
            .and_then(Value::as_i64),
        Some(-32601),
        "try_state must forward to downstream runtime-client: {:?}",
        lines[2]
    );
    // Tier 3 billing mutator is structurally blocked with -32601 even when downstream is live.
    assert_eq!(lines[3]["error"]["code"], -32601);
}

#[test]
fn run_cli_direct_library_dispatch_rejects_bad_flag_combos() {
    let tmp = tempdir().unwrap();
    let mut env = BTreeMap::new();
    env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());
    let opts = RunCliOptions {
        cwd: tmp.path(),
        env: &env,
        package_root: None,
        current_bin: None,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stderr_is_tty: false,
    };
    assert_eq!(
        run_cli(
            &[
                "lint".to_string(),
                "--local".to_string(),
                "--remote".to_string()
            ],
            &opts
        ),
        2
    );
    assert_eq!(
        run_cli(
            &["lint".to_string(), "--issue".to_string(), "42".to_string()],
            &opts
        ),
        2
    );

    // Verify `-VV` with live mock server returns exact engine_sha + formats via release helper.
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let origin = format!("http://127.0.0.1:{port}");
    let handle = thread::spawn(move || {
        if let Ok((mut s, _)) = listener.accept() {
            let mut r = BufReader::new(&s);
            let mut l = String::new();
            let _ = r.read_line(&mut l);
            let body = r#"{"engine_sha":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa","service_sha":"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb","formats":{"interface":["prompt-runtime.interface.v1"],"test":["prompt-runtime.program-scenario.v1"],"app_map":["prompt-runtime.app-map.v1"]}}"#;
            let resp = format!(
                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            let _ = s.write_all(resp.as_bytes());
        }
    });
    let mut vv_env = BTreeMap::new();
    vv_env.insert("PDD_RUNTIME_URL".to_string(), origin);
    let read_tok = |_: &BTreeMap<String, String>| Some("ghp_tok".to_string());
    let ports = pdd_setup::release::DetailedVersionPorts {
        read_token: Some(&read_tok),
        get_metadata: None,
    };
    let res = pdd_setup::release::run_detailed_version("0.1.57", &vv_env, &ports);
    assert_eq!(res.exit_code, 0);
    assert!(res.stdout.contains("PDD interpreter: aaaaaaaa"));
    assert!(res.stdout.contains("PDD service: bbbbbbbb"));
    assert!(res
        .stdout
        .contains("Interface formats: prompt-runtime.interface.v1"));
    handle.join().unwrap();
}

#[test]
fn wave2_0154_cli_wiring_vector_export_live_local_serve_and_autopilot() {
    let tmp = tempdir().unwrap();
    let home = tempdir().unwrap();
    let state = tempdir().unwrap();
    init_git_repo(tmp.path());
    write_demo_repo(tmp.path());
    commit_all(tmp.path());

    let pdd_bin = env!("CARGO_BIN_EXE_pdd");
    let run_pdd = |args: &[&str]| {
        Command::new(pdd_bin)
            .args(args)
            .current_dir(tmp.path())
            .env("HOME", home.path())
            .env("PDD_STATE_DIR", state.path())
            .envs(mock_lint::HOSTED_TEST_ENV)
            .output()
            .unwrap()
    };

    // 1. Parser wiring for all 0.1.54 flags on test, try, vector export, autopilot pr, autopilot tick --json
    let test_plan = parse_argv(
        &[
            "test".to_string(),
            "--retry-unresolved".to_string(),
            "20260401-120000-ab12".to_string(),
            "--fresh".to_string(),
            "--json".to_string(),
        ],
        |_| None,
    )
    .unwrap();
    assert_eq!(test_plan.local, "runtime-check");
    assert_eq!(
        test_plan.options["--retry-unresolved"].as_str(),
        Some("20260401-120000-ab12")
    );

    let live_test_plan = parse_argv(
        &[
            "test".to_string(),
            "calc".to_string(),
            "--command-manifest".to_string(),
            "manifest.json".to_string(),
            "--allow-live-writes".to_string(),
        ],
        |_| None,
    )
    .unwrap();
    assert_eq!(live_test_plan.local, "runtime-check");
    assert_eq!(
        live_test_plan.options["--command-manifest"].as_str(),
        Some("manifest.json")
    );
    assert!(live_test_plan.options["--allow-live-writes"].is_flag());

    let mock_test_plan = parse_argv(
        &["test".to_string(), "calc".to_string(), "--mock".to_string()],
        |_| None,
    )
    .unwrap();
    assert_eq!(mock_test_plan.local, "runtime-check");
    assert!(mock_test_plan.options["--mock"].is_flag());

    let retired_err = parse_argv(
        &[
            "test".to_string(),
            "calc".to_string(),
            "--live-local".to_string(),
        ],
        |_| None,
    )
    .expect_err("retired --live-local must exit 2");
    assert_eq!(retired_err.exit_code, 2);
    assert!(retired_err.message.contains("--live-local was removed"));

    let serve_plan = parse_argv(
        &[
            ".".to_string(),
            "--serve".to_string(),
            "8090".to_string(),
            "--allow-origins".to_string(),
            "https://example.com".to_string(),
            "--trust-proxy".to_string(),
            "--serve-token".to_string(),
            "secret".to_string(),
            "--serve-header".to_string(),
            "X-API-Key".to_string(),
        ],
        |_| None,
    )
    .unwrap();
    assert_eq!(serve_plan.local, "runtime-try");
    assert_eq!(serve_plan.options["--serve"].as_str(), Some("8090"));
    assert_eq!(
        serve_plan.options["--allow-origins"].as_str(),
        Some("https://example.com")
    );
    assert!(serve_plan.options["--trust-proxy"].is_flag());
    assert_eq!(serve_plan.options["--serve-token"].as_str(), Some("secret"));
    assert_eq!(
        serve_plan.options["--serve-header"].as_str(),
        Some("X-API-Key")
    );

    let autopilot_plan =
        parse_argv(&["autopilot".to_string(), "--json".to_string()], |_| None).unwrap();
    assert_eq!(autopilot_plan.local, "autopilot");
    assert!(autopilot_plan.options["--json"].is_flag());

    let pr_err = parse_argv(&["autopilot".to_string(), "pr".to_string()], |_| None)
        .expect_err("removed autopilot pr must be rejected");
    assert_eq!(pr_err.exit_code, 2);

    let start_err = parse_argv(
        &[
            "autopilot".to_string(),
            "start".to_string(),
            "--mode".to_string(),
            "pr".to_string(),
        ],
        |_| None,
    )
    .expect_err("removed autopilot start must be rejected");
    assert_eq!(start_err.exit_code, 2);
    assert!(start_err
        .message
        .contains("pdd autopilot start was removed"));

    // 2. `pdd vector export` dry-run & --write --split --max-steps --json
    let formal_spec = tmp.path().join("cases.formal.json");
    fs::write(
        &formal_spec,
        r#"{
  "schema_version": "pdd.formal-vectors.v1",
  "story_path": "user_stories/calc.md",
  "entry_path": "prompts/calc.prompt.md",
  "default_op": "add",
  "default_criterion": "1",
  "cases": [
    { "id": "c1", "input": { "a": 2, "b": 3 }, "expect": { "/sum": 5 } },
    { "id": "c2", "input": { "a": 4, "b": 1 }, "expect": { "/sum": 5 } }
  ]
}"#,
    )
    .unwrap();
    let vec_out = run_pdd(&[
        "vector",
        "export",
        formal_spec.to_str().unwrap(),
        "--out",
        "tests/calc.formal.json",
        "--max-steps",
        "1",
        "--split",
        "--write",
        "--json",
    ]);
    assert_eq!(
        vec_out.status.code(),
        Some(0),
        "vector export failed: stderr={}",
        String::from_utf8_lossy(&vec_out.stderr)
    );
    let vec_json: Value = serde_json::from_slice(&vec_out.stdout).unwrap();
    assert_eq!(vec_json["ok"], true);
    assert_eq!(vec_json["written"], true);
    assert_eq!(vec_json["files"].as_array().unwrap().len(), 2);

    // 3. `pdd test --affected --files --json` works offline (0 AI, 0 network)
    let aff = run_pdd(&["test", "--affected", "--files", "--json"]);
    assert_eq!(
        aff.status.code(),
        Some(0),
        "affected --files failed: stderr={}",
        String::from_utf8_lossy(&aff.stderr)
    );
    let aff_json: Value = serde_json::from_slice(&aff.stdout).unwrap();
    assert!(aff_json.get("files").is_some());

    // 4. Local-proof & `--mock` CLI guardrails:
    //    - retired `--live-local` exits 2 with guidance;
    //    - missing manifest exits 2;
    //    - explicit `--sandbox os` with no declared live clauses or manifest reports Not proved (exit 3);
    //    - contradictory `--mock --sandbox os` exits 2;
    //    - standalone .prompt.md with `--command-manifest` exits 2.
    let retired_out = run_pdd(&["test", "--live-local"]);
    assert_eq!(retired_out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&retired_out.stderr).contains("--live-local was removed"));
    assert_eq!(
        run_pdd(&["test", "--command-manifest", "m.json"])
            .status
            .code(),
        Some(2)
    );
    assert_eq!(run_pdd(&["test", "--sandbox", "os"]).status.code(), Some(3));
    assert_eq!(
        run_pdd(&["test", "--mock", "--sandbox", "os"])
            .status
            .code(),
        Some(2)
    );
    assert_eq!(
        run_pdd(&["prompts/calc.prompt.md", "--command-manifest", "m.json"])
            .status
            .code(),
        Some(2)
    );

    // 5. Removed `pdd autopilot pr` exits 2 and never writes pdd.json (0.1.54 parity)
    let pr_out = run_pdd(&["autopilot", "pr"]);
    assert_eq!(pr_out.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&pr_out.stdout).is_empty(),
        "stdout={}",
        String::from_utf8_lossy(&pr_out.stdout)
    );
    assert!(
        String::from_utf8_lossy(&pr_out.stderr)
            .contains("Unknown subcommand \"pr\" for pdd autopilot"),
        "stderr={}",
        String::from_utf8_lossy(&pr_out.stderr)
    );
    assert!(
        !tmp.path().join("pdd.json").exists(),
        "rejected autopilot pr must not create pdd.json"
    );

    // 6. `pdd autopilot` and `pdd autopilot --json` return the skill-first guide cleanly
    let ap_text = run_pdd(&["autopilot"]);
    assert_eq!(ap_text.status.code(), Some(0));
    let ap_stdout = String::from_utf8_lossy(&ap_text.stdout);
    assert!(ap_stdout.contains("/autopilot"), "stdout={ap_stdout}");
    assert!(ap_stdout.contains("$autopilot"), "stdout={ap_stdout}");
    assert!(ap_stdout.contains("pdd setup"), "stdout={ap_stdout}");
    assert!(
        ap_stdout.contains("pdd install herdr"),
        "stdout={ap_stdout}"
    );
    assert!(ap_stdout.contains("pdd metrics"), "stdout={ap_stdout}");

    let ap_json_out = run_pdd(&["autopilot", "--json"]);
    assert_eq!(ap_json_out.status.code(), Some(0));
    let ap_json: Value = serde_json::from_slice(&ap_json_out.stdout).unwrap();
    assert_eq!(ap_json["schema_version"], "pdd.autopilot-guide.v1");
    assert_eq!(ap_json["skill"], "/autopilot");
    assert_eq!(ap_json["codex_skill"], "$autopilot");
    assert_eq!(ap_json["default_runner"], "subagents");
    assert_eq!(ap_json["mission_control_runner"], "herdr");

    // 7. `pdd test --journeys --files --json` exits 2 when no root journeys exist
    let journeys = run_pdd(&["test", "--journeys", "--files", "--json"]);
    assert_eq!(journeys.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&journeys.stderr).contains("No root product journeys found"),
        "stderr={}",
        String::from_utf8_lossy(&journeys.stderr)
    );

    // 8. `pdd test --affected --files` plain text includes `Affected selection:` and `target:` line
    let aff_text = run_pdd(&["test", "--affected", "--files"]);
    assert_eq!(aff_text.status.code(), Some(0));
    let aff_stdout = String::from_utf8_lossy(&aff_text.stdout);
    assert!(
        aff_stdout.contains("Affected selection:"),
        "stdout={aff_stdout}"
    );
    assert!(
        aff_stdout.contains("target: user_stories/calc.md"),
        "expected target line in stdout={aff_stdout}"
    );

    // 9. Unique prompt stem (`pdd adder -- --help`) from subdirectory `sub/` resolves `prompts/adder.prompt.md` cleanly,
    // while bare `pdd adder --help` shows focused CLI help with exit 0 and zero runtime calls.
    // Use `kind: native-only` frontmatter so `@promptdriven/runtime-client` (2.2.0 through 2.4.0+)
    // rejects the non-CLI prompt offline with exit 125 without requiring hosted `gh auth` admission.
    fs::write(
        tmp.path().join("prompts/adder.prompt.md"),
        r#"---
kind: native-only
reason: local non-CLI fixture used to verify prompt-stem dispatch from subdirectories
---
# Adder

Non-CLI test fixture.
"#,
    )
    .unwrap();
    let sub_dir = tmp.path().join("sub");
    fs::create_dir_all(&sub_dir).unwrap();
    fs::write(sub_dir.join("README.md"), "subdir\n").unwrap();
    commit_all(tmp.path());
    for dir in [tmp.path(), sub_dir.as_path()] {
        let cli_help = Command::new(pdd_bin)
            .args(["adder", "--help"])
            .current_dir(dir)
            .env("HOME", home.path())
            .env("PDD_STATE_DIR", state.path())
            .envs(mock_lint::HOSTED_TEST_ENV)
            .output()
            .unwrap();
        assert_eq!(
            cli_help.status.code(),
            Some(0),
            "cwd={} stderr={}",
            dir.display(),
            String::from_utf8_lossy(&cli_help.stderr)
        );
        assert!(
            String::from_utf8_lossy(&cli_help.stdout).contains("<PROMPT.md|STORY|.>"),
            "cwd={} stdout={}",
            dir.display(),
            String::from_utf8_lossy(&cli_help.stdout)
        );

        let stem_help = Command::new(pdd_bin)
            .args(["adder", "--", "--help"])
            .current_dir(dir)
            .env("HOME", home.path())
            .env("PDD_STATE_DIR", state.path())
            .envs(mock_lint::HOSTED_TEST_ENV)
            .output()
            .unwrap();
        assert_eq!(
            stem_help.status.code(),
            Some(125),
            "cwd={} stderr={}",
            dir.display(),
            String::from_utf8_lossy(&stem_help.stderr)
        );
        let stem_help_err = String::from_utf8_lossy(&stem_help.stderr);
        assert!(
            stem_help_err.contains("must declare exactly one command-line program"),
            "cwd={} stderr={stem_help_err}",
            dir.display()
        );
        let stem_help_out = String::from_utf8_lossy(&stem_help.stdout);
        assert!(
            !stem_help_out.contains("Quick start:"),
            "cwd={} stdout={stem_help_out}",
            dir.display()
        );
    }

    // 10. `pdd graph` and `pdd autopilot graph` load seeded cached graph JSON for `--issue 1`
    let graph_cache = home
        .path()
        .join(".cache/pdd/graph/example/cli-fixture.json");
    fs::create_dir_all(graph_cache.parent().unwrap()).unwrap();
    fs::write(
        &graph_cache,
        r#"{"lastSync":"2026-11-18T12:00:00Z","graph":{"repository":"example/cli-fixture","capturedAt":"2026-11-18T12:00:00Z","nodes":[{"key":"https://github.com/example/cli-fixture/issues/1","title":"Root E2E issue","dependencyState":"ready","reviewState":"current","executionState":"idle","eligible":true,"reasons":[],"blockers":[],"facts":[]}],"edges":[]}}"#,
    )
    .unwrap();
    // #3802 retired `pdd graph` cleanly with exit 2.
    {
        let g = run_pdd(&["graph", "--repo", "example/cli-fixture", "--issue", "1"]);
        assert_eq!(g.status.code(), Some(2));
        let g_err = String::from_utf8_lossy(&g.stderr);
        assert!(g_err.contains("pdd graph was removed"), "stderr={g_err}");
    }

    // 11. `pdd metrics` accepts 0.1.57 repeatable --repo, --tz, --day-start, --window, --markdown, --offline
    let m_plan = parse_argv(
        &[
            "metrics".to_string(),
            "--repo".to_string(),
            "promptdriven/pdd".to_string(),
            "--repo".to_string(),
            "promptdriven/runtime".to_string(),
            "--tz".to_string(),
            "America/Los_Angeles".to_string(),
            "--day-start".to_string(),
            "08:00".to_string(),
            "--window".to_string(),
            "24h".to_string(),
            "--markdown".to_string(),
            "--offline".to_string(),
        ],
        |_| None,
    )
    .unwrap();
    assert_eq!(m_plan.local, "metrics");
    assert_eq!(
        m_plan.options["--repo"].as_list(),
        Some(
            &[
                "promptdriven/pdd".to_string(),
                "promptdriven/runtime".to_string()
            ][..]
        )
    );
}

#[test]
fn timeout_options_convert_minutes_to_seconds_for_test_and_remote_lint() {
    // Unit-level conversion verification: CLI takes minutes, CheckOptions stores seconds.
    let test_plan = parse_argv(
        &[
            "test".to_string(),
            "--timeout".to_string(),
            "5".to_string(),
            "--batch-timeout".to_string(),
            "10".to_string(),
        ],
        |_| None,
    )
    .unwrap();
    let test_opts = build_test_check_options(&test_plan);
    assert_eq!(test_opts.timeout_secs, Some(300));
    assert_eq!(test_opts.batch_timeout_secs, Some(600));

    let max_plan = parse_argv(
        &[
            "test".to_string(),
            "--timeout".to_string(),
            "120".to_string(),
            "--batch-timeout".to_string(),
            "1440".to_string(),
        ],
        |_| None,
    )
    .unwrap();
    let max_opts = build_test_check_options(&max_plan);
    assert_eq!(max_opts.timeout_secs, Some(7_200));
    assert_eq!(max_opts.batch_timeout_secs, Some(86_400));

    let lint_plan = parse_argv(
        &[
            "lint".to_string(),
            "--remote".to_string(),
            "--timeout".to_string(),
            "5".to_string(),
        ],
        |_| None,
    )
    .unwrap();
    let lint_opts = build_lint_remote_check_options(&lint_plan);
    assert_eq!(lint_opts.timeout_secs, Some(300));

    let default_plan = parse_argv(&["test".to_string()], |_| None).unwrap();
    let default_opts = build_test_check_options(&default_plan);
    assert_eq!(default_opts.timeout_secs, None);
    assert_eq!(default_opts.batch_timeout_secs, None);

    // End-to-end proof: `--timeout 1` (1 minute = 60s) must NOT time out after 1 second.
    let tmp = tempdir().unwrap();
    let home = tempdir().unwrap();
    let state = tempdir().unwrap();
    init_git_repo(tmp.path());
    write_demo_repo(tmp.path());
    commit_all(tmp.path());

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let origin = format!("http://127.0.0.1:{port}");
    let stop_srv = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let stop_bg = std::sync::Arc::clone(&stop_srv);
    let _ = listener.set_nonblocking(true);
    let server = thread::spawn(move || {
        let mut last_lint_id = String::new();
        let mut last_lint_reply = String::new();
        let mut last_check_id = String::new();
        while !stop_bg.load(std::sync::atomic::Ordering::Relaxed) {
            let mut stream = match listener.accept() {
                Ok((s, _)) => s,
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(10));
                    continue;
                }
                Err(_) => break,
            };
            let _ = stream.set_nonblocking(false);
            let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut req_line = String::new();
            if reader.read_line(&mut req_line).unwrap_or(0) == 0 {
                continue;
            }
            let mut content_len = 0usize;
            loop {
                let mut h = String::new();
                if reader.read_line(&mut h).unwrap_or(0) == 0 || h == "\r\n" || h == "\n" {
                    break;
                }
                if let Some((k, v)) = h.split_once(':') {
                    if k.eq_ignore_ascii_case("content-length") {
                        content_len = v.trim().parse().unwrap_or(0);
                    }
                }
            }
            let mut body_bytes = vec![0u8; content_len];
            if content_len > 0 {
                let _ = reader.read_exact(&mut body_bytes);
            }
            let body_str = String::from_utf8_lossy(&body_bytes);
            let mut parts = req_line.split_whitespace();
            let method = parts.next().unwrap_or("");
            let path = parts.next().unwrap_or("");

            let (status, resp_body) = if method == "GET" && path == "/v1/capacity" {
                (
                    "200 OK",
                    r#"{"ok":true,"maintenance":false,"features":["lazy-interfaces"]}"#.to_string(),
                )
            } else if method == "POST" && path == "/v1/sources" {
                ("200 OK", r#"{"ok":true}"#.to_string())
            } else if method == "POST" && path == "/v1/lint" {
                if let Some(pos) = body_str.find("\"requestId\":\"") {
                    let rest = &body_str[pos + 13..];
                    if let Some(end) = rest.find('"') {
                        last_lint_id = rest[..end].to_string();
                    }
                }
                last_lint_reply =
                    mock_lint::passing_lint_job_from_body(&last_lint_id, &body_bytes).to_string();
                (
                    "202 Accepted",
                    format!(
                        r#"{{"id":"{last_lint_id}","requestId":"{last_lint_id}","command":"lint","state":"queued"}}"#
                    ),
                )
            } else if method == "GET"
                && !last_lint_id.is_empty()
                && (path == format!("/v1/runs/{last_lint_id}")
                    || path.starts_with(&format!("/v1/runs/{last_lint_id}?")))
            {
                // Sleep > 1s: the old 60x bug treated `--timeout 1` as 1 second and timed out here!
                thread::sleep(Duration::from_millis(1200));
                ("200 OK", last_lint_reply.clone())
            } else if method == "POST" && path == "/v1/check" {
                if let Some(pos) = body_str.find("\"requestId\":\"") {
                    let rest = &body_str[pos + 13..];
                    if let Some(end) = rest.find('"') {
                        last_check_id = rest[..end].to_string();
                    }
                }
                (
                    "200 OK",
                    format!(
                        r#"{{"id":"{last_check_id}","requestId":"{last_check_id}","command":"check","state":"passed","usage":{{"calls":1,"accounting_complete":true}},"result":{{"exitCode":0,"refusals":[],"checks":[],"failed_checks":[],"report":{{"criterion_results":[{{"criterion_id":"AC1","status":"passed"}}],"samples":[{{"sample":1,"steps":[{{"step_id":"s1","result":{{"sum":5}},"checks":[{{"criterion_id":"AC1","passed":true}}]}}]}}]}}}}}}"#
                    ),
                )
            } else {
                ("404 Not Found", r#"{"error":"unexpected"}"#.to_string())
            };

            let resp = format!(
                "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                resp_body.len()
            );
            let _ = stream.write_all(resp.as_bytes());
        }
    });

    let fake_bin = tempdir().unwrap();
    #[cfg(unix)]
    {
        let gh = fake_bin.path().join("gh");
        test_executable::write_executable(
            &gh,
            "#!/bin/sh\nif [ \"$1\" = auth ]; then echo ghp_mock_timeout_token; exit 0; fi\nif [ \"$1\" = api ]; then echo 'octo 4242'; exit 0; fi\nexit 0\n",
            0o755,
        );
    }
    let sys_path = std::env::var("PATH").unwrap_or_default();
    let pdd_bin = env!("CARGO_BIN_EXE_pdd");
    let out = Command::new(pdd_bin)
        .args(["test", "--timeout", "1", "--batch-timeout", "2", "--json"])
        .current_dir(tmp.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_RUNTIME_URL", &origin)
        .env_remove("GH_TOKEN")
        .env_remove("PDD_RUNTIME_TOKEN")
        .env("PATH", format!("{}:{sys_path}", fake_bin.path().display()))
        .envs(mock_lint::HOSTED_TEST_ENV)
        .output()
        .unwrap();
    stop_srv.store(true, std::sync::atomic::Ordering::Relaxed);
    server.join().unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "pdd test --timeout 1 must wait >1s (60s); stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(parsed["exit_code"], 0);
}

#[test]
fn test_request_uuid_performs_read_only_lookup_and_never_sends_paid_checks() {
    let tmp = tempdir().unwrap();
    let non_git = tempdir().unwrap();
    let home = tempdir().unwrap();
    let state = tempdir().unwrap();
    init_git_repo(tmp.path());
    write_demo_repo(tmp.path());
    commit_all(tmp.path());

    let missing_req_id = "11111111-2222-3333-4444-555555555555";
    let passed_uuid = "22222222-3333-4444-5555-666666666666";
    let recorded: Arc<Mutex<Vec<(String, String)>>> = Arc::new(Mutex::new(Vec::new()));
    let recorded_srv = Arc::clone(&recorded);

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let origin = format!("http://127.0.0.1:{port}");
    let server = thread::spawn(move || {
        for _ in 0..6 {
            let Ok((mut stream, _)) = listener.accept() else {
                break;
            };
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut req_line = String::new();
            if reader.read_line(&mut req_line).unwrap_or(0) == 0 {
                continue;
            }
            let mut parts = req_line.split_whitespace();
            let method = parts.next().unwrap_or("").to_string();
            let path = parts.next().unwrap_or("").to_string();
            recorded_srv
                .lock()
                .unwrap()
                .push((method.clone(), path.clone()));

            let (status, body) = if method == "GET" && path == format!("/v1/runs/{missing_req_id}")
            {
                (
                    "404 Not Found",
                    r#"{"error":{"code":"not-found","message":"Run not found"}}"#.to_string(),
                )
            } else if method == "GET" && path == format!("/v1/runs/{passed_uuid}") {
                (
                    "200 OK",
                    format!(
                        r#"{{"id":"{passed_uuid}","requestId":"{passed_uuid}","command":"check","state":"passed","scenario":"tests/calc.json","story":"calc","usage":{{"calls":2,"accounting_complete":true,"model":"fixture-model"}},"result":{{"checks":[],"failed_checks":[]}}}}"#
                    ),
                )
            } else {
                (
                    "500 Internal Server Error",
                    r#"{"error":"must never post"}"#.to_string(),
                )
            };

            let resp = format!(
                "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            let _ = stream.write_all(resp.as_bytes());
        }
    });

    let pdd_bin = env!("CARGO_BIN_EXE_pdd");
    let run_in = |dir: &Path, args: &[&str], telemetry: &str| {
        Command::new(pdd_bin)
            .args(args)
            .current_dir(dir)
            .env("HOME", home.path())
            .env("PDD_STATE_DIR", state.path())
            .env("PDD_RUNTIME_URL", &origin)
            .env("PDD_INTERNAL_TELEMETRY", telemetry)
            .env("GH_TOKEN", "ghp_mock_request_token")
            .envs(mock_lint::HOSTED_TEST_ENV)
            .output()
            .unwrap()
    };

    // 1. Invalid UUID and conflicting flags/operands MUST fail with exit 2 and ZERO network calls.
    for (idx, bad) in [
        &["test", "--request", "not-a-uuid"][..],
        &["test", "--request", missing_req_id, "calc"][..],
        &["test", "--request", missing_req_id, "--fresh"][..],
        &["test", "--request", missing_req_id, "--timeout", "5"][..],
        &["test", "--request", missing_req_id, "--read"][..],
        &[
            "test",
            "--request",
            missing_req_id,
            "--command-manifest",
            "m.json",
        ][..],
    ]
    .into_iter()
    .enumerate()
    {
        let out = run_in(tmp.path(), bad, "");
        assert_eq!(
            out.status.code(),
            Some(2),
            "expected exit 2 for invalid --request case #{idx}, got {:?}, stderr={}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    assert!(
        recorded.lock().unwrap().is_empty(),
        "invalid --request invocations must make zero HTTP requests"
    );

    // 2. Missing UUID lookup inside repo -> exit 3, batch=null, 0 AI calls, ZERO batches created, ONLY GET.
    let miss = run_in(
        tmp.path(),
        &["test", "--request", missing_req_id, "--json"],
        "",
    );
    assert_eq!(
        miss.status.code(),
        Some(3),
        "stdout={} stderr={}",
        String::from_utf8_lossy(&miss.stdout),
        String::from_utf8_lossy(&miss.stderr)
    );
    let miss_json: Value = serde_json::from_slice(&miss.stdout).unwrap();
    assert_eq!(miss_json["batch"], Value::Null);
    assert_eq!(miss_json["exit_code"], 3);
    assert!(
        miss_json["summary_line"]
            .as_str()
            .unwrap_or("")
            .contains("0 AI calls"),
        "summary_line={}",
        miss_json["summary_line"]
    );
    assert_eq!(miss_json["rows"][0]["request_id"], missing_req_id);
    assert!(
        !state.path().join("batches").exists(),
        "read-only --request must never create batch directories"
    );

    // 3. Passed UUID lookup inside repo -> exit 0, batch=null, ONLY GET.
    let hit = run_in(
        tmp.path(),
        &["test", "--request", passed_uuid, "--json"],
        "",
    );
    assert_eq!(
        hit.status.code(),
        Some(0),
        "stdout={} stderr={}",
        String::from_utf8_lossy(&hit.stdout),
        String::from_utf8_lossy(&hit.stderr)
    );
    let hit_json: Value = serde_json::from_slice(&hit.stdout).unwrap();
    assert_eq!(hit_json["batch"], Value::Null);
    assert_eq!(hit_json["exit_code"], 0);
    assert_eq!(hit_json["rows"][0]["state"], "passed");
    assert_eq!(hit_json["rows"][0]["calls"], 2);

    assert!(hit_json["rows"][0].get("requested_model").is_none());
    assert!(!String::from_utf8_lossy(&hit.stdout).contains("fixture-model"));

    for (telemetry, expected) in [("true", None), ("1", Some("fixture-model"))] {
        let out = run_in(
            tmp.path(),
            &["test", "--request", passed_uuid, "--json"],
            telemetry,
        );
        assert_eq!(out.status.code(), Some(0));
        let result: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(
            result["rows"][0]
                .get("requested_model")
                .and_then(Value::as_str),
            expected
        );
    }
    let text = run_in(tmp.path(), &["test", "--request", passed_uuid], "");
    assert_eq!(
        text.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&text.stderr)
    );
    let text = String::from_utf8_lossy(&text.stdout);
    assert!(text.contains("calc"));
    assert!(!text.contains("fixture-model"));

    // 4. Passed UUID lookup OUTSIDE a Git repository also succeeds cleanly (0.1.54 parity).
    let outside = run_in(
        non_git.path(),
        &["test", "--request", passed_uuid, "--json"],
        "",
    );
    assert_eq!(
        outside.status.code(),
        Some(0),
        "outside-repo --request failed: stderr={}",
        String::from_utf8_lossy(&outside.stderr)
    );
    let out_json: Value = serde_json::from_slice(&outside.stdout).unwrap();
    assert_eq!(out_json["batch"], Value::Null);
    assert_eq!(out_json["repo"], Value::Null);

    server.join().unwrap();
    let log = recorded.lock().unwrap();
    assert_eq!(log.len(), 6);
    assert!(
        log.iter()
            .all(|(m, p)| m == "GET" && p.starts_with("/v1/runs/")),
        "expected ONLY read-only GET /v1/runs/<UUID>, saw {log:?}"
    );
}

#[test]
fn autopilot_uses_only_the_explicit_profile_and_preserves_its_values() {
    let temp = tempdir().unwrap();
    let home = temp.path().join("home");
    let cwd = temp.path().join("work");
    let default = home.join(".config/pdd-autopilot/profile.md");
    fs::create_dir_all(default.parent().unwrap()).unwrap();
    fs::create_dir(&cwd).unwrap();
    fs::write(&default, "mode: auto\nreviewer_cli: default-reviewer\n").unwrap();
    fs::write(
        cwd.join("observe.md"),
        "---\r\nmode: 'observe' # comment\r\nreviewer_cli: pdd-claude\r\nstate_root: \"~/state # local\"\r\nrunner: exec\r\n---\r\nmode: auto\r\n",
    ).unwrap();
    let run = |profile: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(["autopilot", "--json"])
            .current_dir(&cwd)
            .env("HOME", &home)
            .env("PDD_STATE_DIR", temp.path().join("pdd-state"))
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env("PDD_AUTOPILOT_PROFILE", profile)
            .output()
            .unwrap();
        assert!(output.stderr.is_empty(), "{:?}", output.stderr);
        (
            output.status.code(),
            serde_json::from_slice::<Value>(&output.stdout).unwrap(),
        )
    };
    let (code, guide) = run("observe.md");
    assert_eq!(code, Some(0));
    assert_eq!(guide["profile_mode"], "observe");
    assert_eq!(guide["reviewer_cli"], "pdd-claude");
    assert_eq!(guide["active_runner"], "exec");
    assert_eq!(
        guide["state_root"],
        home.join("state # local").to_str().unwrap()
    );
    assert!(!home.join("state # local").exists());
    let (code, guide) = run("absent.md");
    assert_eq!(code, Some(1));
    assert_eq!(guide["code"], "invalid_profile");
    assert!(guide.get("active_runner").is_none());
}

#[test]
fn autopilot_pr_rejected_and_start_checks_and_try_no_open_wired() {
    let tmp = tempdir().unwrap();
    let home = tempdir().unwrap();
    let state = tempdir().unwrap();
    init_git_repo(tmp.path());
    write_demo_repo(tmp.path());
    commit_all(tmp.path());

    let pdd_bin = env!("CARGO_BIN_EXE_pdd");
    let run_pdd = |args: &[&str]| {
        Command::new(pdd_bin)
            .args(args)
            .current_dir(tmp.path())
            .env("HOME", home.path())
            .env("PDD_STATE_DIR", state.path())
            .env("PDD_NO_UPDATE_CHECK", "1")
            .output()
            .unwrap()
    };

    // 1. Legacy `pdd autopilot pr` exits 2 with generic unsupported error, and removed
    //    subcommands (`start`, `stop`, `status`, `tick`, `cluster`, `investigate`, `eject`)
    //    exit 2 pointing to `/autopilot` and `pdd autopilot`.
    let pr_out = run_pdd(&["autopilot", "pr"]);
    assert_eq!(pr_out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&pr_out.stdout).is_empty());
    assert_eq!(
        String::from_utf8_lossy(&pr_out.stderr).trim(),
        "Unknown subcommand \"pr\" for pdd autopilot. Valid subcommands: check-policy, verify-receipt, ship-check, preflight, watch. Run pdd autopilot --help."
    );
    for sub in [
        "start",
        "stop",
        "status",
        "tick",
        "cluster",
        "investigate",
        "eject",
    ] {
        let out = run_pdd(&["autopilot", sub]);
        assert_eq!(out.status.code(), Some(2), "autopilot {sub}");
        assert!(String::from_utf8_lossy(&out.stdout).is_empty());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains(&format!("pdd autopilot {sub} was removed")),
            "autopilot {sub}: stderr={stderr}"
        );
    }
    assert!(!tmp.path().join("pdd.json").exists());

    // 2. `pdd autopilot --json` detects `herdr` on PATH cleanly without side effects.
    let fake_bin = tempdir().unwrap();
    #[cfg(unix)]
    {
        let herdr_bin = fake_bin.path().join("herdr");
        test_executable::write_executable(&herdr_bin, "#!/bin/sh\nexit 0\n", 0o755);
    }
    let with_herdr = Command::new(pdd_bin)
        .args(["autopilot", "--json"])
        .current_dir(tmp.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", fake_bin.path())
        .output()
        .unwrap();
    assert_eq!(with_herdr.status.code(), Some(0));
    let with_herdr_json: Value = serde_json::from_slice(&with_herdr.stdout).unwrap();
    assert_eq!(with_herdr_json["herdr_detected"], true);
    assert_eq!(with_herdr_json["herdr_session_active"], false);
    assert_eq!(with_herdr_json["active_runner"], "subagents");

    let empty_bin = tempdir().unwrap();
    let without_herdr = Command::new(pdd_bin)
        .args(["autopilot", "--json"])
        .current_dir(tmp.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", empty_bin.path())
        .output()
        .unwrap();
    assert_eq!(without_herdr.status.code(), Some(0));
    let without_herdr_json: Value = serde_json::from_slice(&without_herdr.stdout).unwrap();
    assert_eq!(without_herdr_json["herdr_detected"], false);
    assert_eq!(without_herdr_json["active_runner"], "subagents");

    // 2b. P1-3 regression: `pdd autopilot --json` also detects `~/.local/bin/herdr` when PATH is empty.
    #[cfg(unix)]
    {
        let local_home = tempdir().unwrap();
        let local_bin = local_home.path().join(".local/bin");
        fs::create_dir_all(&local_bin).unwrap();
        let local_herdr = local_bin.join("herdr");
        test_executable::write_executable(&local_herdr, "#!/bin/sh\nexit 0\n", 0o755);

        let with_local_herdr = Command::new(pdd_bin)
            .args(["autopilot", "--json"])
            .current_dir(tmp.path())
            .env("HOME", local_home.path())
            .env("PDD_STATE_DIR", state.path())
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env("PATH", empty_bin.path())
            .output()
            .unwrap();
        assert_eq!(with_local_herdr.status.code(), Some(0));
        let local_json: Value = serde_json::from_slice(&with_local_herdr.stdout).unwrap();
        assert_eq!(local_json["herdr_detected"], true);
        assert_eq!(local_json["herdr_session_active"], false);
        assert_eq!(local_json["active_runner"], "subagents");
    }

    // 3. `pdd <STORY|PROMPT|.> --no-open` forwards `no_open: true` cleanly in both leading & trailing positions.
    for argv in [
        vec!["calc".to_string(), "--no-open".to_string()],
        vec!["--no-open".to_string(), "calc".to_string()],
        vec![
            "prompts/calc.prompt.md".to_string(),
            "--no-open".to_string(),
        ],
        vec![".".to_string(), "--no-open".to_string()],
    ] {
        let plan = parse_argv(&argv, |w| resolve_local_direct_target(w, tmp.path())).unwrap();
        assert_eq!(plan.local, "runtime-try");
        let opts = build_try_options(&plan);
        assert!(opts.no_open, "no_open must be true for {argv:?}");
    }
    let open_plan = parse_argv(&[".".to_string()], |_| None).unwrap();
    assert!(!build_try_options(&open_plan).no_open);

    // 4. Local-proof flags on direct try reject serve-security flags matching runtime-seam.mjs.
    let bad_live_try = run_pdd(&[
        "calc",
        "--command-manifest",
        "m.json",
        "--serve-token",
        "tok",
    ]);
    assert_eq!(bad_live_try.status.code(), Some(2));
}

#[test]
fn help_prompting_never_prints_nonexistent_cwd_skill_path() {
    let sandbox = tempdir().unwrap();
    let bin_dir = sandbox.path().join("bin");
    let work_dir = sandbox.path().join("work");
    let home_dir = sandbox.path().join("home");
    fs::create_dir_all(&bin_dir).unwrap();
    fs::create_dir_all(&work_dir).unwrap();
    fs::create_dir_all(&home_dir).unwrap();

    // Stage the compiled binary in an isolated directory without adjacent `skills/` or `package.json`.
    // Prefer a hard link (never opens the destination for writing) and retry on Linux ETXTBSY
    // if a sibling test thread forks while a fallback copy fd is closing.
    let standalone_bin = bin_dir.join("pdd");
    if fs::hard_link(env!("CARGO_BIN_EXE_pdd"), &standalone_bin).is_err() {
        fs::copy(env!("CARGO_BIN_EXE_pdd"), &standalone_bin).unwrap();
    }
    let run_standalone = |cmd: &mut Command| -> std::process::Output {
        for attempt in 0..20 {
            match cmd.output() {
                Ok(out) => return out,
                Err(err)
                    if err.kind() == std::io::ErrorKind::ExecutableFileBusy && attempt < 19 =>
                {
                    std::thread::sleep(std::time::Duration::from_millis(15));
                }
                Err(err) => panic!("failed to execute {}: {err}", standalone_bin.display()),
            }
        }
        unreachable!()
    };

    let work_str = work_dir.to_string_lossy().into_owned();
    let cwd_fake_skill = work_dir.join("skills/pdd/SKILL.md");

    // 1. Before `pdd setup`: standalone binary with empty HOME must NEVER print `<cwd>/skills/pdd/SKILL.md`.
    {
        let argv = &["help", "prompting"][..];
        let mut cmd = Command::new(&standalone_bin);
        cmd.args(argv)
            .current_dir(&work_dir)
            .env_clear()
            .env("HOME", &home_dir)
            .env("PATH", "/usr/bin:/bin")
            .env("PDD_NO_UPDATE_CHECK", "1");
        let out = run_standalone(&mut cmd);
        assert_eq!(
            out.status.code(),
            Some(0),
            "argv={argv:?} stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            !stdout.contains(&work_str),
            "standalone help must never print cwd path ({work_str}): {stdout}"
        );
        assert!(
            !stdout.contains(&cwd_fake_skill.to_string_lossy().into_owned()),
            "must never print nonexistent cwd skill path: {stdout}"
        );
        assert!(
            stdout.contains("pdd setup"),
            "missing setup guidance when skills are not yet installed: {stdout}"
        );
    }

    // 2. After `pdd setup --yes` installs embedded skills into HOME/.agents/skills/pdd:
    //    `pdd help prompting` and `pdd help` print the REAL existing `~/.agents/skills/pdd/` paths.
    let mut setup_cmd = Command::new(&standalone_bin);
    setup_cmd
        .args(["setup", "--yes"])
        .current_dir(&work_dir)
        .env_clear()
        .env("HOME", &home_dir)
        .env("PATH", format!("{}:/usr/bin:/bin", bin_dir.display()))
        .env("PDD_NO_UPDATE_CHECK", "1")
        // A real PATH may lack gh or Node 22; --yes must not install packages on this machine.
        .env("PDD_RUNTIME_CLIENT_NO_INSTALL", "1")
        .env("PDD_SETUP_NO_INSTALL", "1");
    let setup_out = run_standalone(&mut setup_cmd);
    assert_eq!(
        setup_out.status.code(),
        Some(0),
        "standalone setup failed: stderr={}",
        String::from_utf8_lossy(&setup_out.stderr)
    );
    let installed_skill = home_dir.join(".agents/skills/pdd/SKILL.md");
    let installed_guide = home_dir.join(".agents/skills/pdd/references/prompting.md");
    assert!(installed_skill.is_file());
    assert!(installed_guide.is_file());

    {
        let argv = &["help", "prompting"][..];
        let mut cmd = Command::new(&standalone_bin);
        cmd.args(argv)
            .current_dir(&work_dir)
            .env_clear()
            .env("HOME", &home_dir)
            .env("PATH", "/usr/bin:/bin")
            .env("PDD_NO_UPDATE_CHECK", "1");
        let out = run_standalone(&mut cmd);
        assert_eq!(out.status.code(), Some(0));
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            !stdout.contains(&work_str),
            "help must never use cwd path: {stdout}"
        );
        assert!(
            stdout.contains(&format!("Skill: {}", installed_skill.display())),
            "expected installed skill path in stdout: {stdout}"
        );
        assert!(
            stdout.contains(&format!("Prompting guide: {}", installed_guide.display())),
            "expected installed guide path in stdout: {stdout}"
        );
    }

    // 3. `resolve_help_doc_paths` also discovers `~/.claude/skills/pdd` when `~/.agents` is absent.
    let claude_home = tempdir().unwrap();
    let claude_skill_dir = claude_home.path().join(".claude/skills/pdd/references");
    fs::create_dir_all(&claude_skill_dir).unwrap();
    fs::write(
        claude_home.path().join(".claude/skills/pdd/SKILL.md"),
        "# skill\n",
    )
    .unwrap();
    fs::write(claude_skill_dir.join("prompting.md"), "# guide\n").unwrap();
    let mut claude_env = BTreeMap::new();
    claude_env.insert(
        "HOME".to_string(),
        claude_home.path().to_string_lossy().into_owned(),
    );
    let claude_opts = RunCliOptions {
        cwd: &work_dir,
        env: &claude_env,
        package_root: None,
        current_bin: Some(&standalone_bin),
        stdin_is_tty: false,
        stdout_is_tty: false,
        stderr_is_tty: false,
    };
    let (sk, gd) = resolve_help_doc_paths(&claude_opts).expect("claude installed skill");
    assert_eq!(sk, claude_home.path().join(".claude/skills/pdd/SKILL.md"));
    assert_eq!(
        gd,
        claude_home
            .path()
            .join(".claude/skills/pdd/references/prompting.md")
    );

    // 4. `resolve_help_doc_paths` also discovers `~/.gemini/skills/pdd` via shared user_skill_root_paths.
    let gemini_home = tempdir().unwrap();
    let gemini_skill_dir = gemini_home.path().join(".gemini/skills/pdd/references");
    fs::create_dir_all(&gemini_skill_dir).unwrap();
    fs::write(
        gemini_home.path().join(".gemini/skills/pdd/SKILL.md"),
        "# skill\n",
    )
    .unwrap();
    fs::write(gemini_skill_dir.join("prompting.md"), "# guide\n").unwrap();
    let mut gemini_env = BTreeMap::new();
    gemini_env.insert(
        "HOME".to_string(),
        gemini_home.path().to_string_lossy().into_owned(),
    );
    let gemini_opts = RunCliOptions {
        cwd: &work_dir,
        env: &gemini_env,
        package_root: None,
        current_bin: Some(&standalone_bin),
        stdin_is_tty: false,
        stdout_is_tty: false,
        stderr_is_tty: false,
    };
    let (sk, gd) = resolve_help_doc_paths(&gemini_opts).expect("gemini installed skill");
    assert_eq!(sk, gemini_home.path().join(".gemini/skills/pdd/SKILL.md"));
    assert_eq!(
        gd,
        gemini_home
            .path()
            .join(".gemini/skills/pdd/references/prompting.md")
    );
}

#[test]
fn test_diff_and_base_scope_story_selection_and_reject_conflicts() {
    let tmp = tempdir().unwrap();
    let home = tempdir().unwrap();
    let state = tempdir().unwrap();
    init_git_repo(tmp.path());

    fs::create_dir_all(tmp.path().join("prompts")).unwrap();
    fs::create_dir_all(tmp.path().join("user_stories")).unwrap();
    fs::create_dir_all(tmp.path().join("tests")).unwrap();

    for name in ["alpha", "beta"] {
        fs::write(
            tmp.path().join(format!("prompts/{name}.prompt.md")),
            format!("# {name}\n\nComputes {name}.\n"),
        )
        .unwrap();
        fs::write(
            tmp.path().join(format!("user_stories/{name}.md")),
            format!("# {name}\n\n## Acceptance criteria\n\n1. {name} returns ok.\n"),
        )
        .unwrap();
        fs::write(
            tmp.path().join(format!("tests/{name}.json")),
            format!(
                r#"{{"story_path":"user_stories/{name}.md","entry_path":"prompts/{name}.prompt.md","steps":[{{"step_id":"s1","operation":"run","input":{{}},"checks":[["AC1","result","/ok","=",true]]}}]}}"#
            ),
        )
        .unwrap();
    }
    commit_all(tmp.path());

    // Second commit modifies ONLY `prompts/alpha.prompt.md`.
    fs::write(
        tmp.path().join("prompts/alpha.prompt.md"),
        "# alpha\n\nComputes alpha v2 cleanly.\n",
    )
    .unwrap();
    commit_all(tmp.path());

    let pdd_bin = env!("CARGO_BIN_EXE_pdd");
    let run_pdd = |args: &[&str]| {
        Command::new(pdd_bin)
            .args(args)
            .current_dir(tmp.path())
            .env("HOME", home.path())
            .env("PDD_STATE_DIR", state.path())
            .envs(mock_lint::HOSTED_TEST_ENV)
            .output()
            .unwrap()
    };

    // Baseline unscoped `--files --json` includes BOTH alpha and beta.
    let all_out = run_pdd(&["test", "--files", "--json"]);
    assert_eq!(all_out.status.code(), Some(0));
    let all_json: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    let all_tests: Vec<&str> = all_json["rows"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|r| r["test"].as_str())
        .collect();
    assert_eq!(all_tests, vec!["tests/alpha.json", "tests/beta.json"]);

    // #3802 removed --base/--diff/--lint from `pdd test`; `pdd lint --diff HEAD~1 --json` handles diff-scoped lint.
    for bad in [
        &["test", "--base", "HEAD~1"][..],
        &["test", "--diff", "HEAD~1"][..],
        &["test", "--lint"][..],
        &["test", "--local"][..],
        &["test", "--remote"][..],
    ] {
        let out = run_pdd(bad);
        assert_eq!(
            out.status.code(),
            Some(2),
            "expected exit 2 for {bad:?}, got {:?} stderr={}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let lint_diff = run_pdd(&["lint", "--diff", "HEAD~1", "--json"]);
    assert_eq!(
        lint_diff.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&lint_diff.stderr)
    );
}

#[test]
fn wave_c_update_check_flag_and_pdd_package_root_native_guard() {
    // 1. #3802 removed `pdd update --check`. `--main` still parses so it can print the cargo hint.
    assert!(parse_argv(&["update".to_string(), "--check".to_string()], |_| None).is_err());
    assert!(parse_argv(&["upgrade".to_string(), "--check".to_string()], |_| None).is_err());
    let plan =
        parse_argv(&["update".to_string(), "--main".to_string()], |_| None).expect("parse --main");
    assert_eq!(plan.command_id, "update");
    assert!(plan.options.contains_key("--main"));

    let help = render_help(&["update".to_string()], "");
    assert!(help.contains("pdd update"), "{help}");
    assert!(
        !help.contains("[--main]"),
        "update --help still offers --main: {help}"
    );

    // 2. Real compiled binary with `PDD_PACKAGE_ROOT` pointing at an npm-global JS dir + canary `npm` on PATH.
    #[cfg(unix)]
    {
        let tmp = tempdir().unwrap();
        let home = tmp.path().join("home");
        let spy_bin = tmp.path().join("spy-bin");
        let npm_log = tmp.path().join("npm-called.log");
        let fake_npm_pkg = tmp.path().join("prefix/lib/node_modules/@promptdriven/pdd");
        fs::create_dir_all(&home).unwrap();
        fs::create_dir_all(&spy_bin).unwrap();
        fs::create_dir_all(fake_npm_pkg.join("bin")).unwrap();
        fs::write(fake_npm_pkg.join("bin/pdd.mjs"), "#!/usr/bin/env node\n").unwrap();
        fs::write(
            fake_npm_pkg.join("package.json"),
            r#"{"name":"@promptdriven/pdd","version":"0.1.54","bin":{"pdd":"bin/pdd.mjs"}}"#,
        )
        .unwrap();
        let npm_spy = spy_bin.join("npm");
        test_executable::write_executable(
            &npm_spy,
            format!(
                "#!/bin/sh\necho \"$@\" >> \"{}\"\nexit 0\n",
                npm_log.display()
            ),
            0o755,
        );

        let pdd_bin = env!("CARGO_BIN_EXE_pdd");
        // Verify `pdd update` NEVER invokes canary `npm` when running as native binary even with npm PDD_PACKAGE_ROOT.
        let out = Command::new(pdd_bin)
            .args(["update", "--help"])
            .current_dir(tmp.path())
            .env_clear()
            .env("HOME", &home)
            .env("PDD_PACKAGE_ROOT", &fake_npm_pkg)
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env("PATH", format!("{}:/usr/bin:/bin", spy_bin.display()))
            .output()
            .unwrap();
        assert_ne!(
            out.status.code(),
            Some(2),
            "pdd update --help must be recognized, stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );

        // `pdd update --main` installs nothing: it names the cargo build and exits 2.
        let main = Command::new(pdd_bin)
            .args(["update", "--main"])
            .current_dir(tmp.path())
            .env_clear()
            .env("HOME", &home)
            .env("PDD_PACKAGE_ROOT", &fake_npm_pkg)
            .env("PDD_LAUNCHER", "npm-native")
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env("PATH", format!("{}:/usr/bin:/bin", spy_bin.display()))
            .output()
            .unwrap();
        let main_err = String::from_utf8_lossy(&main.stderr);
        assert_eq!(main.status.code(), Some(2), "stderr={main_err}");
        assert!(
            main_err.contains("cargo install --locked --git https://github.com/promptdriven/pdd pdd-cli pdd-accounts"),
            "{main_err}"
        );
        assert_eq!(main_err.lines().count(), 1, "{main_err}");
        assert!(!npm_log.exists(), "pdd update --main must not run npm");
        assert!(
            !npm_log.exists(),
            "native pdd binary MUST NEVER spawn npm even with npm PDD_PACKAGE_ROOT!"
        );
    }
}

#[test]
fn wave_c_cli_live_local_solo_prompt_and_offline_reconcile_and_lint_local() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let empty_bin = tmp.path().join("empty-bin");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(&empty_bin).unwrap();
    let pdd_bin = env!("CARGO_BIN_EXE_pdd");

    // 1. Solo prompt repo: BOTH `pdd . --command-manifest ...` and `pdd --command-manifest ...` exit 2 with Story-only message.
    let solo = tmp.path().join("solo");
    fs::create_dir_all(solo.join("prompts")).unwrap();
    init_git_repo(&solo);
    fs::write(solo.join("prompts/solo.prompt.md"), "# Solo\nSay hi.\n").unwrap();
    commit_all(&solo);
    for args in [
        &[
            ".",
            "--command-manifest",
            "/does/not/exist/m.json",
            "--no-open",
        ][..],
        &["--command-manifest", "/does/not/exist/m.json", "--no-open"][..],
    ] {
        let out = Command::new(pdd_bin)
            .args(args)
            .current_dir(&solo)
            .env("HOME", &home)
            .env("PDD_STATE_DIR", &state)
            .envs(mock_lint::HOSTED_TEST_ENV)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "args={args:?} stderr={stderr}");
        assert!(
            stderr.contains("Local proof applies to Story runs"),
            "args={args:?} stderr={stderr}"
        );
    }

    // 2. Saved resolved batch with ISO-8601 `created_at` -> `--reconcile` and `--reconcile-stale` exit 0 with NO `gh`.
    let real_solo = fs::canonicalize(&solo).unwrap();
    let batch_id = "20261107-182617-8r61";
    let batch_dir = state.join("batches").join(batch_id);
    fs::create_dir_all(&batch_dir).unwrap();
    fs::write(
        batch_dir.join("batch.json"),
        serde_json::to_string_pretty(&serde_json::json!({
            "version": 1,
            "batch": batch_id,
            "intent": "check",
            "root": real_solo.to_string_lossy(),
            "created_at": "2026-11-07T18:26:17.000Z",
            "rows": [{
                "test": "tests/place-order.json",
                "story": "place-order",
                "state": "passed",
                "calls": 1,
                "accounting_complete": true,
                "request_ids": ["11111111-1111-4111-8111-111111111111"]
            }]
        }))
        .unwrap(),
    )
    .unwrap();

    // Install a canary `gh` ahead of `/usr/bin:/bin`: `git` works, while any `gh` call fails & logs!
    let gh_log = tmp.path().join("gh-called.log");
    #[cfg(unix)]
    {
        let gh_spy = empty_bin.join("gh");
        test_executable::write_executable(
            &gh_spy,
            format!(
                "#!/bin/sh\necho \"$@\" >> \"{}\"\nexit 99\n",
                gh_log.display()
            ),
            0o755,
        );
    }

    let sys_path = std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string());
    let spy_path = format!("{}:{sys_path}", empty_bin.display());
    for (args, needle) in [
        (
            &["test", "--reconcile", batch_id, "--json"][..],
            "\"already-resolved\"",
        ),
        (
            &["test", "--reconcile", batch_id][..],
            "no unresolved prior reservations remain.",
        ),
        (
            &["test", "--reconcile-stale", "--json"][..],
            "\"batches_inspected\":0",
        ),
        (
            &["test", "--reconcile-stale"][..],
            "No unresolved prior reservations found for this repository.",
        ),
    ] {
        let out = Command::new(pdd_bin)
            .args(args)
            .current_dir(&solo)
            .env_clear()
            .env("HOME", &home)
            .env("PDD_STATE_DIR", &state)
            .env("PDD_RUNTIME_URL", "http://127.0.0.1:9")
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env("PATH", &spy_path)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(0), "args={args:?} stderr={stderr}");
        assert!(stdout.contains(needle), "args={args:?} stdout={stdout}");
    }
    assert!(
        !gh_log.exists(),
        "already-resolved --reconcile / --reconcile-stale MUST NEVER invoke gh!"
    );
}

#[test]
fn cli_post_command_skill_sync_emits_skew_warning_on_tty_and_stays_quiet_non_tty() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let claude_pdd = home.join(".claude/skills/pdd");
    fs::create_dir_all(&repo).unwrap();
    fs::create_dir_all(&claude_pdd).unwrap();
    fs::create_dir_all(&state).unwrap();
    assert!(Command::new("git")
        .args(["init", "-q"])
        .current_dir(&repo)
        .status()
        .unwrap()
        .success());
    fs::write(
        claude_pdd.join("SKILL.md"),
        "---\nname: pdd\nmetadata:\n  pdd-skills: 9.9.9\n---\nnewer skill\n",
    )
    .unwrap();
    let ver = env!("CARGO_PKG_VERSION");
    // Exercise cached fast-path as well as fresh state.
    fs::write(
        state.join("skills-sync.json"),
        format!("{{\"version\":\"{ver}\",\"skills\":[\"pdd\",\"autopilot\"]}}\n"),
    )
    .unwrap();

    let pdd_bin = env!("CARGO_BIN_EXE_pdd");
    let sys_path = std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string());

    // 1. Non-TTY run (`pdd test --reconcile-stale` is offline, exits 0, and runs post-command
    //    skill sync): stdout works cleanly and stderr emits ZERO skew warnings.
    let mut non_tty_cmd = Command::new(pdd_bin);
    non_tty_cmd
        .args(["test", "--reconcile-stale"])
        .current_dir(&repo)
        .env_clear()
        .env("PATH", &sys_path)
        .env("HOME", &home)
        .env("USERPROFILE", &home)
        .env("PDD_STATE_DIR", &state)
        .env("PDD_RUNTIME_URL", "http://127.0.0.1:9")
        .env("PDD_NO_UPDATE_CHECK", "1");
    for win_key in ["SYSTEMROOT", "PATHEXT", "COMSPEC"] {
        if let Ok(val) = std::env::var(win_key) {
            non_tty_cmd.env(win_key, val);
        }
    }
    let non_tty = non_tty_cmd.output().unwrap();
    assert_eq!(
        non_tty.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&non_tty.stderr)
    );
    let non_tty_err = String::from_utf8_lossy(&non_tty.stderr);
    assert!(
        !non_tty_err.contains("is older than installed PDD"),
        "non-TTY stderr must stay quiet: {non_tty_err}"
    );

    // 2. Real TTY run emits the deduplicated CLI-older skew warning with `pdd update`.
    #[cfg(unix)]
    {
        use pdd_accounts::core::pty::PtyHandle;
        use std::time::{Duration, Instant};

        let mut env = BTreeMap::new();
        env.insert("PATH".to_string(), sys_path);
        env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
        env.insert(
            "PDD_STATE_DIR".to_string(),
            state.to_string_lossy().into_owned(),
        );
        env.insert(
            "PDD_RUNTIME_URL".to_string(),
            "http://127.0.0.1:9".to_string(),
        );
        env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());
        let args = vec!["test".to_string(), "--reconcile-stale".to_string()];
        let mut pty = PtyHandle::spawn(pdd_bin, &args, &repo, &env, 50, 400).unwrap();
        let deadline = Instant::now() + Duration::from_secs(15);
        let mut acc = Vec::new();
        loop {
            let chunk = pty.read_available(100).unwrap_or_default();
            acc.extend_from_slice(&chunk);
            if chunk.is_empty() && pty.try_wait().unwrap().is_some() {
                loop {
                    let rest = pty.read_available(50).unwrap_or_default();
                    if rest.is_empty() {
                        break;
                    }
                    acc.extend_from_slice(&rest);
                }
                break;
            }
            assert!(Instant::now() < deadline, "pdd on PTY did not exit");
        }
        assert_eq!(pty.wait_exit().unwrap(), 0);
        let pty_out = String::from_utf8_lossy(&acc).replace("\r\n", "\n");
        assert!(
            pty_out.contains("Warning: pdd CLI ")
                && pty_out.contains(ver)
                && pty_out.contains("9.9.9")
                && pty_out.contains("pdd update"),
            "TTY run must emit CLI-older skill skew warning with pdd update:\n{pty_out}"
        );
    }
}

#[test]
fn direct_prompt_trailing_wait_and_interactive_pass_to_program_while_prefix_and_story_parse_as_pdd_options(
) {
    use pdd_cli::parser::ResolvedDirectTarget;

    let to_vec = |items: &[&str]| items.iter().map(|s| (*s).to_string()).collect::<Vec<_>>();

    // Trailing --wait and --interactive after a .prompt.md file MUST stay verbatim as program operands.
    for trailing in [
        &["prompts/tool.prompt.md", "--wait"][..],
        &["prompts/tool.prompt.md", "--interactive"][..],
        &["prompts/tool.prompt.md", "--wait", "--interactive"][..],
        &["prompts/tool.prompt.md", "deploy", "--wait"][..],
    ] {
        let plan = parse_argv(&to_vec(trailing), |_| None).expect("trailing program flags parse");
        assert!(
            plan.options.is_empty(),
            "trailing flags after prompt file must not be captured by pdd: {trailing:?} -> {:?}",
            plan.options
        );
        assert_eq!(plan.operands, to_vec(trailing));
    }

    // Prefix --wait / --interactive before a .prompt.md file belong to pdd, while a trailing one still reaches the program.
    for flag in ["--wait", "--interactive"] {
        let plan = parse_argv(&to_vec(&[flag, "prompts/tool.prompt.md"]), |_| None)
            .expect("prefix flag parses");
        assert!(
            plan.options.contains_key(flag),
            "{flag} missing from options"
        );
        assert_eq!(plan.operands, to_vec(&["prompts/tool.prompt.md"]));
    }
    let mixed = parse_argv(
        &to_vec(&["--interactive", "prompts/tool.prompt.md", "--wait"]),
        |_| None,
    )
    .expect("mixed prefix and trailing flags parse");
    assert!(mixed.options.contains_key("--interactive"));
    assert!(!mixed.options.contains_key("--wait"));
    assert_eq!(
        mixed.operands,
        to_vec(&["prompts/tool.prompt.md", "--wait"])
    );

    // On `.` and Story targets, --wait and --interactive are pdd options.
    let resolve_story = |w: &str| {
        (w == "my-story").then(|| ResolvedDirectTarget {
            kind: "story".to_string(),
            operand: "my-story".to_string(),
        })
    };
    for flag in ["--wait", "--interactive"] {
        let dot_plan = parse_argv(&to_vec(&[".", flag]), |_| None).expect("dot flag parses");
        assert!(dot_plan.options.contains_key(flag));
        assert!(dot_plan.operands.is_empty());

        let story_plan =
            parse_argv(&to_vec(&["my-story", flag]), resolve_story).expect("story flag parses");
        assert!(story_plan.options.contains_key(flag));
        assert_eq!(story_plan.operands, to_vec(&["my-story"]));
    }
}

#[cfg(unix)]
mod autopilot_watch_chaos;
#[cfg(unix)]
mod autopilot_watch_chaos_security;
mod files_planning_scope;
mod indexed_fixture_refusals;
