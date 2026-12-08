//! CLI parser, direct target resolution, and end-to-end `pdd` binary smoke tests
//! covering M1 + M2 + M3 commands.

use pdd_cli::dispatch::{
    build_lint_remote_check_options, build_test_check_options, build_try_options,
    resolve_help_doc_paths, resolve_local_direct_target,
};
use pdd_cli::{parse_argv, render_completion, render_help, run_cli, RunCliOptions};
use pdd_runtime::check::render::exit_for;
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

    for removed in ["simulate", "sim", "try", "workflow", "approve"] {
        let err = parse_argv(&[removed.to_string()], |_| None).unwrap_err();
        assert_eq!(err.exit_code, 2);
        assert!(err.message.contains("was removed"));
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
        &["accounts", "auto", "status"][..],
        &["accounts", "sync", "--quiet"][..],
        &["accounts", "status", "--json"][..],
    ] {
        let out = Command::new(pdd_bin)
            .args(args)
            .current_dir(tmp.path())
            .env("HOME", home_dir.path())
            .env("PDD_STATE_DIR", state_dir.path())
            .env("PDD_NO_UPDATE_CHECK", "1")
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
            r#"{{"jsonrpc":"2.0","id":1,"method":"initialize","params":{{"protocolVersion":"2024-11-05"}}}}"#
        )
        .unwrap();
        writeln!(stdin, r#"{{"jsonrpc":"2.0","id":2,"method":"tools/list"}}"#).unwrap();
    }
    let out = child.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let lines: Vec<Value> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(|l| serde_json::from_str::<Value>(l).unwrap())
        .collect();
    assert_eq!(lines.len(), 2);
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
            "try_save_case"
        ]
    );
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
            .env("PDD_NO_UPDATE_CHECK", "1")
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
            "--live-local".to_string(),
            "--command-manifest".to_string(),
            "manifest.json".to_string(),
            "--allow-live-writes".to_string(),
        ],
        |_| None,
    )
    .unwrap();
    assert_eq!(live_test_plan.local, "runtime-check");
    assert!(live_test_plan.options["--live-local"].is_flag());
    assert_eq!(
        live_test_plan.options["--command-manifest"].as_str(),
        Some("manifest.json")
    );
    assert!(live_test_plan.options["--allow-live-writes"].is_flag());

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

    let tick_plan = parse_argv(
        &[
            "autopilot".to_string(),
            "tick".to_string(),
            "--issue".to_string(),
            "42".to_string(),
            "--mode".to_string(),
            "observe".to_string(),
            "--dry-run".to_string(),
            "--json".to_string(),
        ],
        |_| None,
    )
    .unwrap();
    assert_eq!(tick_plan.local, "autopilot-tick");
    assert_eq!(tick_plan.options["--issue"].as_str(), Some("42"));
    assert!(tick_plan.options["--dry-run"].is_flag());
    assert!(tick_plan.options["--json"].is_flag());

    let pr_err = parse_argv(&["autopilot".to_string(), "pr".to_string()], |_| None)
        .expect_err("removed autopilot pr must be rejected");
    assert_eq!(pr_err.exit_code, 2);

    let mode_pr_err = parse_argv(
        &[
            "autopilot".to_string(),
            "start".to_string(),
            "--mode".to_string(),
            "pr".to_string(),
        ],
        |_| None,
    )
    .expect_err("removed --mode pr must be rejected");
    assert_eq!(mode_pr_err.exit_code, 2);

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

    // 4. `--live-local` CLI guardrails match 0.1.54 exit code 2
    assert_eq!(
        run_pdd(&["test", "--command-manifest", "m.json"])
            .status
            .code(),
        Some(2)
    );
    assert_eq!(run_pdd(&["test", "--live-local"]).status.code(), Some(2));
    assert_eq!(
        run_pdd(&[
            "prompts/calc.prompt.md",
            "--live-local",
            "--command-manifest",
            "m.json"
        ])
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
        String::from_utf8_lossy(&pr_out.stderr).contains("Unsupported command or options in pdd"),
        "stderr={}",
        String::from_utf8_lossy(&pr_out.stderr)
    );
    assert!(
        !tmp.path().join("pdd.json").exists(),
        "rejected autopilot pr must not create pdd.json"
    );

    // 6. `pdd autopilot cluster` and `pdd autopilot eject` parse cleanly in 0.1.57
    let cluster_plan = parse_argv(
        &[
            "autopilot".to_string(),
            "cluster".to_string(),
            "--apply".to_string(),
            "--limit".to_string(),
            "10".to_string(),
            "--json".to_string(),
        ],
        |_| None,
    )
    .unwrap();
    assert_eq!(cluster_plan.local, "autopilot-cluster");
    assert_eq!(cluster_plan.options["--limit"].as_str(), Some("10"));
    let eject_plan = parse_argv(
        &[
            "autopilot".to_string(),
            "eject".to_string(),
            "WORKFLOW.md".to_string(),
            "--force".to_string(),
        ],
        |_| None,
    )
    .unwrap();
    assert_eq!(eject_plan.local, "autopilot-eject");
    assert_eq!(eject_plan.operands, vec!["WORKFLOW.md".to_string()]);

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

    // 9. Unique prompt stem (`pdd adder --help`) from subdirectory `sub/` resolves `prompts/adder.prompt.md` cleanly
    fs::write(
        tmp.path().join("prompts/adder.prompt.md"),
        r#"# Adder

<details><summary>Runtime interface</summary>

```json
{
  "schema_version": "prompt-runtime.interface.v1",
  "status": "approved",
  "entries": [
    {
      "operation": "add",
      "input_schema": {
        "type": "object",
        "properties": { "a": { "type": "number" }, "b": { "type": "number" } },
        "required": ["a", "b"]
      },
      "result_schema": {
        "type": "object",
        "properties": { "sum": { "type": "number" } }
      }
    }
  ],
  "conventions": [],
  "resources": [],
  "calls": []
}
```
</details>
"#,
    )
    .unwrap();
    let sub_dir = tmp.path().join("sub");
    fs::create_dir_all(&sub_dir).unwrap();
    fs::write(sub_dir.join("README.md"), "subdir\n").unwrap();
    commit_all(tmp.path());
    for dir in [tmp.path(), sub_dir.as_path()] {
        let stem_help = Command::new(pdd_bin)
            .args(["adder", "--help"])
            .current_dir(dir)
            .env("HOME", home.path())
            .env("PDD_STATE_DIR", state.path())
            .env("PDD_NO_UPDATE_CHECK", "1")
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
fn cli_product_status_json_consumes_saved_checks_without_runtime_url_or_state_mutation() {
    use pdd_runtime::client::archive::{capture_source, CaptureSourceOptions};
    use serde_json::json;
    use std::os::unix::fs::PermissionsExt;

    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let state_dir = tmp.path().join("state");
    let fake_bin = tmp.path().join("bin");
    fs::create_dir_all(repo.join("product")).unwrap();
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::create_dir_all(repo.join("user_stories")).unwrap();
    fs::create_dir_all(repo.join("tests")).unwrap();
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&fake_bin).unwrap();

    init_git_repo(&repo);
    let fixture_root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("test/runtime/product-saved-checks.json");
    let fixture_doc: Value =
        serde_json::from_str(&fs::read_to_string(&fixture_root).unwrap()).unwrap();
    for (k, v) in fixture_doc["initial_world"]["files"].as_object().unwrap() {
        let rel = k.strip_prefix("/project/").unwrap();
        let target = repo.join(rel);
        fs::create_dir_all(target.parent().unwrap()).unwrap();
        fs::write(&target, v["content"].as_str().unwrap()).unwrap();
    }
    fs::write(
        repo.join("prompts/order.prompt.md"),
        "# Order\n\n<details><summary>Runtime interface</summary>\n\n```json\n{\"status\":\"approved\",\"entries\":[{\"operation\":\"place\",\"input_schema\":{\"type\":\"object\"},\"result_schema\":{\"type\":\"object\"}}],\"calls\":[],\"resources\":[],\"conventions\":[]}\n```\n</details>\n",
    )
    .unwrap();
    let mut test_paths = Vec::new();
    for id in ["S01", "S02", "S03", "S04", "S010"] {
        let sp = format!("user_stories/{id}-saved.md");
        let tp = format!("tests/{id}-saved.json");
        fs::write(
            repo.join(&sp),
            format!("# {id}\n\n## Acceptance criteria\n\n1. Order succeeds.\n"),
        )
        .unwrap();
        let doc = json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": sp,
            "criteria": [{ "id": "AC1", "text": "Order succeeds." }],
            "initial_world": {},
            "simulation": {},
            "context": [],
            "steps": [{
                "step_id": "step-1",
                "entry_path": "prompts/order.prompt.md",
                "operation": "place",
                "input": {},
                "checks": [{ "criterion_id": "AC1", "target": "result", "path": "/ok", "op": "equals", "value": true }]
            }]
        });
        fs::write(repo.join(&tp), serde_json::to_string_pretty(&doc).unwrap()).unwrap();
        test_paths.push(tp);
    }
    commit_all(&repo);
    for args in [
        &[
            "remote",
            "add",
            "origin",
            "https://github.com/example/coffee.git",
        ][..],
        &["update-ref", "refs/remotes/origin/alpha", "HEAD"][..],
    ] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(&repo)
            .status()
            .unwrap()
            .success());
    }
    let real_repo = fs::canonicalize(&repo).unwrap();
    let run_dir = real_repo.join(".git/pdd/runs/81");
    fs::create_dir_all(&run_dir).unwrap();
    fs::write(
        run_dir.join("status.json"),
        serde_json::to_string(&json!({
            "v": 1,
            "number": 81,
            "workflow": "feature",
            "root": real_repo.to_string_lossy(),
            "productMarker": "<!-- pdd-product: run=server-1 -->",
            "state": "running",
            "done": {},
            "runtimeHistory": [],
            "stage": { "id": "prompt-story" }
        }))
        .unwrap(),
    )
    .unwrap();

    // Seed saved batch in PDD_STATE_DIR/batches/ matching 0.1.54 producer format (basename `story` + `story_path`!).
    let captured = capture_source(
        &real_repo,
        &CaptureSourceOptions {
            tests: Some(&test_paths),
            extra_paths: &[],
            extra_files: &[],
            app_map: None,
            exclude_fixture_projects: false,
        },
    )
    .unwrap();
    let batch_id = "20261030-120000-abcd";
    let batch_dir = state_dir.join("batches").join(batch_id);
    fs::create_dir_all(&batch_dir).unwrap();
    let mut rows = Vec::new();
    for (idx, id) in ["S01", "S02", "S03", "S04", "S010"].iter().enumerate() {
        let req_id = format!("11111111-1111-4111-8111-11111111111{idx}");
        let sp = format!("user_stories/{id}-saved.md");
        let tp = format!("tests/{id}-saved.json");
        rows.push(json!({
            "story": format!("{id}-saved"),
            "story_path": sp,
            "test": tp,
            "request_ids": [req_id],
            "state": "passed",
            "ended_at": 2000,
            "criteria_total": 1,
            "criterion_texts": { "AC1": "Order succeeds." },
            "steps": [{
                "step_id": "step-1",
                "entry_path": "prompts/order.prompt.md",
                "operation": "place",
                "checks": [{ "criterion_id": "AC1", "target": "result", "path": "/ok", "op": "equals", "value": true }]
            }]
        }));
        let receipt = json!({
            "requestId": req_id,
            "id": req_id,
            "command": "check",
            "state": "passed",
            "usage": { "calls": 1 },
            "result": {
                "exitCode": 0,
                "refusals": [],
                "report": {
                    "criterion_results": [{ "criterion_id": "AC1", "status": "passed" }],
                    "samples": [{
                        "sample": 1,
                        "steps": [{ "step_id": "step-1", "checks": [{ "criterion_id": "AC1", "passed": true }] }]
                    }]
                }
            }
        });
        fs::write(
            batch_dir.join(format!("{req_id}.json")),
            serde_json::to_string(&receipt).unwrap(),
        )
        .unwrap();
    }
    fs::write(
        batch_dir.join("batch.json"),
        serde_json::to_string(&json!({
            "version": 1,
            "batch": batch_id,
            "root": real_repo.to_string_lossy(),
            "intent": "check",
            "created_at": "2026-10-30T12:00:00.000Z",
            "source_sha256": captured.sha256(),
            "rows": rows,
        }))
        .unwrap(),
    )
    .unwrap();

    // Deterministic metadata-only fake `gh` shim (refuses auth/user calls!).
    let gh_path = fake_bin.join("gh");
    fs::write(
        &gh_path,
        r#"#!/bin/sh
issue='{"number":81,"body":"<!-- pdd-product: run=server-1 -->","state":"OPEN","author_association":"MEMBER","user":{"login":"member"},"created_at":"2026-10-01T00:00:00Z"}'
if [ "$1" = "repo" ]; then
  printf '{"nameWithOwner":"example/coffee","defaultBranchRef":{"name":"alpha"},"url":"https://github.com/example/coffee"}\n'
elif [ "$1" = "api" ]; then
  case "$2" in
    search/issues\?*) printf '{"items":[%s],"total_count":1,"incomplete_results":false}\n' "$issue" ;;
    */timeline\?*) printf '[]\n' ;;
    repos/example/coffee/issues/81) printf 'HTTP/2 200 OK\n\n%s\n' "$issue" ;;
    *) printf 'Forbidden fixture gh %s\n' "$*" >&2; exit 91 ;;
  esac
else
  printf 'Forbidden fixture gh %s\n' "$*" >&2; exit 91
fi
"#,
    )
    .unwrap();
    fs::set_permissions(&gh_path, fs::Permissions::from_mode(0o755)).unwrap();

    let before_entries: Vec<String> = fs::read_dir(&batch_dir)
        .unwrap()
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .collect();

    let pdd_bin = env!("CARGO_BIN_EXE_pdd");
    let orig_path = std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string());
    let out = Command::new(pdd_bin)
        .args(["product", "status", "--json"])
        .current_dir(&real_repo)
        .env("HOME", &home)
        .env("PDD_STATE_DIR", &state_dir)
        .env("PDD_RUNTIME_URL", "invalid-reader-must-not-resolve-runtime")
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PATH", format!("{}:{orig_path}", fake_bin.display()))
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let status: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(
        status["parts"][1],
        json!({ "part": "server", "total": 4, "pass": 4, "stale": 0, "notRun": 0 })
    );
    assert_eq!(
        status["slices"][0],
        json!({ "slice": "1", "total": 13, "pass": 4, "stale": 0, "notRun": 9 })
    );
    assert_eq!(status["runs"][0]["state"], "running (step: prompt-story)");
    let after_entries: Vec<String> = fs::read_dir(&batch_dir)
        .unwrap()
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(before_entries, after_entries);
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
    let server = thread::spawn(move || {
        // Expect: GET /v1/capacity, POST /v1/lint (202 queued), GET /v1/runs/<lint_id> (delayed 1.2s -> passed),
        // POST /v1/check (202 queued), GET /v1/runs/<check_id> (passed).
        let mut last_lint_id = String::new();
        let mut last_check_id = String::new();
        for _ in 0..8 {
            let Ok((mut stream, _)) = listener.accept() else {
                break;
            };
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
            } else if method == "POST" && path == "/v1/lint" {
                if let Some(pos) = body_str.find("\"requestId\":\"") {
                    let rest = &body_str[pos + 13..];
                    if let Some(end) = rest.find('"') {
                        last_lint_id = rest[..end].to_string();
                    }
                }
                (
                    "202 Accepted",
                    format!(
                        r#"{{"id":"{last_lint_id}","requestId":"{last_lint_id}","command":"lint","state":"queued"}}"#
                    ),
                )
            } else if method == "GET"
                && !last_lint_id.is_empty()
                && path == format!("/v1/runs/{last_lint_id}")
            {
                // Sleep > 1s: the old 60x bug treated `--timeout 1` as 1 second and timed out here!
                thread::sleep(Duration::from_millis(1200));
                (
                    "200 OK",
                    format!(
                        r#"{{"id":"{last_lint_id}","requestId":"{last_lint_id}","command":"lint","state":"passed","result":{{"problems":[],"complete":true,"problems_complete":true}}}}"#
                    ),
                )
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
                        r#"{{"id":"{last_check_id}","requestId":"{last_check_id}","command":"check","state":"passed","usage":{{"calls":1,"accounting_complete":true}},"result":{{"checks":[],"failed_checks":[]}}}}"#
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
            if !last_check_id.is_empty() {
                break;
            }
        }
    });

    let pdd_bin = env!("CARGO_BIN_EXE_pdd");
    let out = Command::new(pdd_bin)
        .args(["test", "--timeout", "1", "--batch-timeout", "2", "--json"])
        .current_dir(tmp.path())
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", state.path())
        .env("PDD_RUNTIME_URL", &origin)
        .env("GH_TOKEN", "ghp_mock_timeout_token")
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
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

    let missing_uuid = "11111111-2222-3333-4444-555555555555";
    let passed_uuid = "22222222-3333-4444-5555-666666666666";
    let recorded: Arc<Mutex<Vec<(String, String)>>> = Arc::new(Mutex::new(Vec::new()));
    let recorded_srv = Arc::clone(&recorded);

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let origin = format!("http://127.0.0.1:{port}");
    let server = thread::spawn(move || {
        for _ in 0..3 {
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

            let (status, body) = if method == "GET" && path == format!("/v1/runs/{missing_uuid}") {
                (
                    "404 Not Found",
                    r#"{"error":{"code":"not-found","message":"Run not found"}}"#.to_string(),
                )
            } else if method == "GET" && path == format!("/v1/runs/{passed_uuid}") {
                (
                    "200 OK",
                    format!(
                        r#"{{"id":"{passed_uuid}","requestId":"{passed_uuid}","command":"check","state":"passed","scenario":"tests/calc.json","story":"calc","usage":{{"calls":2,"accounting_complete":true}},"result":{{"checks":[],"failed_checks":[]}}}}"#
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
    let run_in = |dir: &Path, args: &[&str]| {
        Command::new(pdd_bin)
            .args(args)
            .current_dir(dir)
            .env("HOME", home.path())
            .env("PDD_STATE_DIR", state.path())
            .env("PDD_RUNTIME_URL", &origin)
            .env("GH_TOKEN", "ghp_mock_request_token")
            .env("PDD_NO_UPDATE_CHECK", "1")
            .output()
            .unwrap()
    };

    // 1. Invalid UUID and conflicting flags/operands MUST fail with exit 2 and ZERO network calls.
    for bad in [
        &["test", "--request", "not-a-uuid"][..],
        &["test", "--request", missing_uuid, "calc"][..],
        &["test", "--request", missing_uuid, "--fresh"][..],
        &["test", "--request", missing_uuid, "--timeout", "5"][..],
        &["test", "--request", missing_uuid, "--read"][..],
        &[
            "test",
            "--request",
            missing_uuid,
            "--live-local",
            "--command-manifest",
            "m.json",
        ][..],
    ] {
        let out = run_in(tmp.path(), bad);
        assert_eq!(
            out.status.code(),
            Some(2),
            "expected exit 2 for {bad:?}, got {:?}, stderr={}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    assert!(
        recorded.lock().unwrap().is_empty(),
        "invalid --request invocations must make zero HTTP requests"
    );

    // 2. Missing UUID lookup inside repo -> exit 3, batch=null, 0 AI calls, ZERO batches created, ONLY GET.
    let miss = run_in(tmp.path(), &["test", "--request", missing_uuid, "--json"]);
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
    assert_eq!(miss_json["rows"][0]["request_id"], missing_uuid);
    assert!(
        !state.path().join("batches").exists(),
        "read-only --request must never create batch directories"
    );

    // 3. Passed UUID lookup inside repo -> exit 0, batch=null, ONLY GET.
    let hit = run_in(tmp.path(), &["test", "--request", passed_uuid, "--json"]);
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

    // 4. Passed UUID lookup OUTSIDE a Git repository also succeeds cleanly (0.1.54 parity).
    let outside = run_in(
        non_git.path(),
        &["test", "--request", passed_uuid, "--json"],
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
    assert_eq!(log.len(), 3);
    assert!(
        log.iter()
            .all(|(m, p)| m == "GET" && p.starts_with("/v1/runs/")),
        "expected ONLY read-only GET /v1/runs/<UUID>, saw {log:?}"
    );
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

    // 1. Legacy `pdd autopilot pr` and `pdd autopilot start --mode pr` exit 2 matching 0.1.54.
    for argv in [
        &["autopilot", "pr"][..],
        &["autopilot", "start", "--mode", "pr"][..],
    ] {
        let out = run_pdd(argv);
        assert_eq!(out.status.code(), Some(2), "argv={argv:?}");
        assert!(String::from_utf8_lossy(&out.stdout).is_empty());
        assert_eq!(
            String::from_utf8_lossy(&out.stderr).trim(),
            "Unsupported command or options in pdd. Run pdd --help for local authoring tools."
        );
    }
    assert!(!tmp.path().join("pdd.json").exists());

    // 2. `pdd autopilot start` accepts 0.1.57 --mode observe|auto, --provider, --once, --json (and rejects retired --checks).
    let bad_checks = run_pdd(&["autopilot", "start", "--checks", "4"]);
    assert_eq!(bad_checks.status.code(), Some(2));
    let start_plan = parse_argv(
        &[
            "autopilot".to_string(),
            "start".to_string(),
            "--mode".to_string(),
            "observe".to_string(),
            "--provider".to_string(),
            "codex".to_string(),
            "--once".to_string(),
            "--json".to_string(),
        ],
        |_| None,
    )
    .unwrap();
    assert_eq!(start_plan.options["--mode"].as_str(), Some("observe"));
    assert_eq!(start_plan.options["--provider"].as_str(), Some("codex"));
    assert!(start_plan.options["--once"].is_flag());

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

    // 4. `--live-local` on direct try rejects serve-security flags matching runtime-seam.mjs.
    let bad_live_try = run_pdd(&[
        "calc",
        "--live-local",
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

    // Copy the compiled binary to an isolated directory without adjacent `skills/` or `package.json`.
    let standalone_bin = bin_dir.join("pdd");
    fs::copy(env!("CARGO_BIN_EXE_pdd"), &standalone_bin).unwrap();

    let work_str = work_dir.to_string_lossy().into_owned();
    let cwd_fake_skill = work_dir.join("skills/pdd/SKILL.md");

    // 1. Before `pdd setup`: standalone binary with empty HOME must NEVER print `<cwd>/skills/pdd/SKILL.md`.
    {
        let argv = &["help", "prompting"][..];
        let out = Command::new(&standalone_bin)
            .args(argv)
            .current_dir(&work_dir)
            .env_clear()
            .env("HOME", &home_dir)
            .env("PATH", "/usr/bin:/bin")
            .env("PDD_NO_UPDATE_CHECK", "1")
            .output()
            .unwrap();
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
    let setup_out = Command::new(&standalone_bin)
        .args(["setup", "--yes"])
        .current_dir(&work_dir)
        .env_clear()
        .env("HOME", &home_dir)
        .env("PATH", format!("{}:/usr/bin:/bin", bin_dir.display()))
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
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
        let out = Command::new(&standalone_bin)
            .args(argv)
            .current_dir(&work_dir)
            .env_clear()
            .env("HOME", &home_dir)
            .env("PATH", "/usr/bin:/bin")
            .env("PDD_NO_UPDATE_CHECK", "1")
            .output()
            .unwrap();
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
            .env("PDD_NO_UPDATE_CHECK", "1")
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
        use std::os::unix::fs::PermissionsExt;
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
        fs::write(
            &npm_spy,
            format!(
                "#!/bin/sh\necho \"$@\" >> \"{}\"\nexit 0\n",
                npm_log.display()
            ),
        )
        .unwrap();
        let mut perms = fs::metadata(&npm_spy).unwrap().permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&npm_spy, perms).unwrap();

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

    // 1. Solo prompt repo: BOTH `pdd . --live-local ...` and `pdd --live-local ...` exit 2 with Story-only message.
    let solo = tmp.path().join("solo");
    fs::create_dir_all(solo.join("prompts")).unwrap();
    init_git_repo(&solo);
    fs::write(solo.join("prompts/solo.prompt.md"), "# Solo\nSay hi.\n").unwrap();
    commit_all(&solo);
    for args in [
        &[
            ".",
            "--live-local",
            "--command-manifest",
            "/does/not/exist/m.json",
            "--no-open",
        ][..],
        &[
            "--live-local",
            "--command-manifest",
            "/does/not/exist/m.json",
            "--no-open",
        ][..],
    ] {
        let out = Command::new(pdd_bin)
            .args(args)
            .current_dir(&solo)
            .env("HOME", &home)
            .env("PDD_STATE_DIR", &state)
            .env("PDD_NO_UPDATE_CHECK", "1")
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "args={args:?} stderr={stderr}");
        assert!(
            stderr.contains("--live-local applies to Story runs"),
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
        use std::os::unix::fs::PermissionsExt;
        let gh_spy = empty_bin.join("gh");
        fs::write(
            &gh_spy,
            format!(
                "#!/bin/sh\necho \"$@\" >> \"{}\"\nexit 99\n",
                gh_log.display()
            ),
        )
        .unwrap();
        let mut perms = fs::metadata(&gh_spy).unwrap().permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&gh_spy, perms).unwrap();
    }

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
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env("PATH", format!("{}:/usr/bin:/bin", empty_bin.display()))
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

/// Client JIT CLI wiring (`prompts/cli/client-jit-cli.prompt.md`): parsing, argument guards,
/// Node preflight, bridge delegation through real subprocesses, and proof that ordinary
/// commands never start Node.
mod client_jit {
    use pdd_cli::dispatch::jit_request_for_plan;
    use pdd_cli::{parse_argv, OptionValue};
    use pdd_runtime::jit::{check_node, JitCommand, NodeCheck, NODE_REQUIRED_MESSAGE};
    use serde_json::Value;
    use std::collections::BTreeMap;
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::{Command, Output};
    use tempfile::{tempdir, TempDir};

    fn argv(words: &[&str]) -> Vec<String> {
        words.iter().map(|s| (*s).to_string()).collect()
    }

    fn parse(words: &[&str]) -> pdd_cli::ParsedPlan {
        parse_argv(&argv(words), |_| None).expect("parses")
    }

    #[test]
    fn parses_jit_routes_and_builds_bridge_argv() {
        let plan = parse(&["jit", "status", "--json"]);
        assert_eq!(plan.command_id, "jit.status");
        assert_eq!(plan.local, "jit");
        let req = jit_request_for_plan(&plan).unwrap();
        assert_eq!(req.command, JitCommand::Status);
        assert_eq!(req.args, argv(&["--json"]));
        assert!(req.json);

        let plan = parse(&[
            "jit",
            "compile",
            "prompts/calc.prompt.md",
            "--operation",
            "add",
            "--force",
            "--provider",
            "codex",
            "--json",
        ]);
        assert_eq!(plan.command_id, "jit.compile");
        let req = jit_request_for_plan(&plan).unwrap();
        assert_eq!(req.command, JitCommand::Compile);
        assert_eq!(
            req.args,
            argv(&[
                "prompts/calc.prompt.md",
                "--operation",
                "add",
                "--force",
                "--provider",
                "codex",
                "--json"
            ])
        );

        let req = jit_request_for_plan(&parse(&["jit", "compile"])).unwrap();
        assert!(req.args.is_empty());
        assert!(!req.json);

        let req = jit_request_for_plan(&parse(&["jit", "invalidate", "--all"])).unwrap();
        assert_eq!(req.command, JitCommand::Invalidate);
        assert_eq!(req.args, argv(&["--all"]));
        let req = jit_request_for_plan(&parse(&[
            "jit",
            "invalidate",
            "prompts/a.prompt.md",
            "--json",
        ]))
        .unwrap();
        assert_eq!(req.args, argv(&["prompts/a.prompt.md", "--json"]));
    }

    #[test]
    fn parses_test_jit_flags() {
        let plan = parse(&["test", "--jit", "user_stories/calc.md", "--json"]);
        assert_eq!(plan.local, "runtime-check");
        assert_eq!(plan.options.get("--jit"), Some(&OptionValue::Flag));
        let req = jit_request_for_plan(&plan).unwrap();
        assert_eq!(req.command, JitCommand::Test);
        assert_eq!(req.args, argv(&["user_stories/calc.md", "--json"]));

        let plan = parse(&["test", "--no-jit", "--files"]);
        assert_eq!(plan.options.get("--no-jit"), Some(&OptionValue::Flag));
        assert!(!plan.options.contains_key("--jit"));
    }

    #[test]
    fn argument_guards_refuse_before_node() {
        for words in [
            &["jit", "invalidate"][..],
            &["jit", "invalidate", "prompts/a.prompt.md", "--all"][..],
            &["test", "--jit", "--no-jit"][..],
            &["test", "--jit", "--fresh"][..],
            &["test", "--jit", "--target", "code"][..],
        ] {
            assert!(jit_request_for_plan(&parse(words)).is_err(), "{words:?}");
        }
        // Unknown options and extra operands are refused by the parser.
        assert!(parse_argv(&argv(&["jit", "status", "--all"]), |_| None).is_err());
        assert!(parse_argv(&argv(&["jit", "compile", "a", "b"]), |_| None).is_err());
        // `pdd jit` alone shows help.
        assert_eq!(parse(&["jit"]).local, "help");
    }

    // ---- real subprocess tests ----

    struct Sandbox {
        _dir: TempDir,
        root: PathBuf,
        repo: PathBuf,
        home: PathBuf,
        state: PathBuf,
        fake_bin: PathBuf,
        marker: PathBuf,
    }

    fn sandbox() -> Sandbox {
        let dir = tempdir().unwrap();
        let root = fs::canonicalize(dir.path()).unwrap();
        let repo = root.join("repo");
        let home = root.join("home");
        let state = root.join("state");
        let fake_bin = root.join("fake-bin");
        for d in [&repo, &home, &state, &fake_bin] {
            fs::create_dir_all(d).unwrap();
        }
        fs::create_dir_all(repo.join("prompts")).unwrap();
        fs::create_dir_all(repo.join("user_stories")).unwrap();
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::write(
            repo.join("prompts/calc.prompt.md"),
            "# Calculator\n\nAdds two integers.\n",
        )
        .unwrap();
        fs::write(
            repo.join("user_stories/calc.md"),
            "# Calc\n\nAs a developer, I want to add two integers so I get their sum.\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n",
        )
        .unwrap();
        for args in [
            &["init", "-q"][..],
            &["config", "user.email", "test@example.com"][..],
            &["config", "user.name", "Test User"][..],
            &["add", "-A"][..],
            &["commit", "-q", "-m", "init"][..],
        ] {
            assert!(Command::new("git")
                .args(args)
                .current_dir(&repo)
                .status()
                .unwrap()
                .success());
        }
        let marker = root.join("node-calls.log");
        Sandbox {
            _dir: dir,
            root,
            repo,
            home,
            state,
            fake_bin,
            marker,
        }
    }

    const SECRET: &str = "ghp_abcdefghijklmnopqrstuvwxyz0123";

    #[cfg(unix)]
    fn write_executable(path: &Path, body: &str) {
        use std::os::unix::fs::PermissionsExt;
        fs::write(path, body).unwrap();
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }

    /// A shell `node` that logs every call. For a bridge run it prints a JSON echo of what it got.
    #[cfg(unix)]
    fn install_fake_node(sb: &Sandbox, version: &str) {
        let script = format!(
            r#"#!/bin/sh
    echo "$*" >> "{marker}"
    if [ "$1" = "--version" ]; then echo "{version}"; exit 0; fi
    printf '{{"argv":"%s","state":"%s","workspace":"%s","runtime":"%s","client":"%s","cwd":"%s"}}\n' "$*" "$PDD_STATE_DIR" "$PDD_JIT_WORKSPACE" "$PDD_RUNTIME_URL" "$PDD_RUNTIME_CLIENT_PATH" "$(pwd -P)"
    echo "progress {SECRET}" >&2
    exit "${{STUB_EXIT:-0}}"
    "#,
            marker = sb.marker.display()
        );
        write_executable(&sb.fake_bin.join("node"), &script);
    }

    fn base_env(sb: &Sandbox, path: &str) -> BTreeMap<String, String> {
        let mut env: BTreeMap<String, String> = std::env::vars()
            .filter(|(k, _)| {
                !k.starts_with("PDD_") && !matches!(k.as_str(), "GH_TOKEN" | "GITHUB_TOKEN")
            })
            .collect();
        env.insert("PATH".to_string(), path.to_string());
        env.insert("HOME".to_string(), sb.home.display().to_string());
        env.insert("PDD_STATE_DIR".to_string(), sb.state.display().to_string());
        env
    }

    fn run_pdd(args: &[&str], cwd: &Path, env: &BTreeMap<String, String>) -> Output {
        Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(args)
            .current_dir(cwd)
            .env_clear()
            .envs(env)
            .output()
            .unwrap()
    }

    /// `first`, then only system folders for `git`, so no other `pdd` install is on PATH.
    fn path_with(first: &Path) -> String {
        format!("{}:/usr/bin:/bin", first.display())
    }

    #[cfg(unix)]
    #[test]
    fn ordinary_commands_never_start_node() {
        let sb = sandbox();
        install_fake_node(&sb, "v22.14.0");
        let env = base_env(&sb, &path_with(&sb.fake_bin));
        for args in [
            &["--version"][..],
            &["status", "--json"][..],
            &["lint"][..],
            &["owner", "prompts/calc.prompt.md"][..],
            &["test", "--files", "user_stories/calc.md"][..],
            &["test", "--no-jit", "--files", "user_stories/calc.md"][..],
            &["test", "--help"][..],
            &["jit", "--help"][..],
        ] {
            let _ = run_pdd(args, &sb.repo, &env);
            assert!(
                !sb.marker.exists(),
                "pdd {args:?} started node: {:?}",
                fs::read_to_string(&sb.marker)
            );
        }
        // --no-jit gives the same answer as the default Check.
        let plain = run_pdd(&["test", "--files", "user_stories/calc.md"], &sb.repo, &env);
        let explicit = run_pdd(
            &["test", "--no-jit", "--files", "user_stories/calc.md"],
            &sb.repo,
            &env,
        );
        assert_eq!(plain.status.code(), explicit.status.code());
        assert_eq!(plain.stdout, explicit.stdout);
    }

    #[cfg(unix)]
    #[test]
    fn usage_errors_exit_2_without_node() {
        let sb = sandbox();
        install_fake_node(&sb, "v22.14.0");
        let env = base_env(&sb, &path_with(&sb.fake_bin));
        for args in [
            &["jit", "invalidate"][..],
            &["test", "--jit", "--no-jit"][..],
            &["test", "--jit", "--fresh"][..],
        ] {
            let out = run_pdd(args, &sb.repo, &env);
            assert_eq!(out.status.code(), Some(2), "{args:?}");
            assert!(!sb.marker.exists(), "{args:?} started node");
        }
    }

    #[cfg(unix)]
    #[test]
    fn old_or_missing_node_exits_2_with_one_line() {
        let sb = sandbox();
        install_fake_node(&sb, "v18.0.0");
        let bridge = sb.root.join("bridge.mjs");
        fs::write(&bridge, "").unwrap();
        let mut env = base_env(&sb, &path_with(&sb.fake_bin));
        env.insert(
            "PDD_JIT_BRIDGE_PATH".to_string(),
            bridge.display().to_string(),
        );
        for args in [&["jit", "status"][..], &["test", "--jit"][..]] {
            let out = run_pdd(args, &sb.repo, &env);
            assert_eq!(out.status.code(), Some(2), "{args:?}");
            assert_eq!(
                String::from_utf8_lossy(&out.stderr),
                format!("{NODE_REQUIRED_MESSAGE}\n")
            );
            assert!(out.stdout.is_empty());
        }
        // Only the version probe ran; the bridge never started.
        let calls = fs::read_to_string(&sb.marker).unwrap();
        assert!(calls.lines().all(|l| l == "--version"), "{calls}");

        // No node anywhere on PATH.
        let empty = sb.root.join("empty-bin");
        fs::create_dir_all(&empty).unwrap();
        env.insert("PATH".to_string(), empty.display().to_string());
        let out = run_pdd(&["jit", "compile", "--json"], &sb.repo, &env);
        assert_eq!(out.status.code(), Some(2));
        assert_eq!(
            String::from_utf8_lossy(&out.stderr),
            format!("{NODE_REQUIRED_MESSAGE}\n")
        );
    }

    #[cfg(unix)]
    #[test]
    fn missing_bridge_override_exits_2() {
        let sb = sandbox();
        install_fake_node(&sb, "v22.14.0");
        let mut env = base_env(&sb, &path_with(&sb.fake_bin));
        env.insert(
            "PDD_JIT_BRIDGE_PATH".to_string(),
            sb.root.join("nope/bridge.mjs").display().to_string(),
        );
        let out = run_pdd(&["jit", "status"], &sb.repo, &env);
        assert_eq!(out.status.code(), Some(2));
        assert_eq!(
            String::from_utf8_lossy(&out.stderr),
            "PDD_JIT_BRIDGE_PATH does not name a file.\n"
        );
    }

    #[cfg(unix)]
    #[test]
    fn fake_node_bridge_receives_argv_env_and_returns_exit_code() {
        let sb = sandbox();
        install_fake_node(&sb, "v22.14.0");
        let bridge = sb.root.join("stub-bridge.mjs");
        fs::write(&bridge, "").unwrap();
        let mut env = base_env(&sb, &path_with(&sb.fake_bin));
        env.insert(
            "PDD_JIT_BRIDGE_PATH".to_string(),
            bridge.display().to_string(),
        );
        env.insert(
            "PDD_RUNTIME_CLIENT_PATH".to_string(),
            "/opt/runtime-client".to_string(),
        );
        env.insert("STUB_EXIT".to_string(), "7".to_string());
        let sub = sb.repo.join("src");
        let out = run_pdd(&["jit", "invalidate", "--all", "--json"], &sub, &env);
        assert_eq!(out.status.code(), Some(7));
        let doc: Value = serde_json::from_slice(&out.stdout).expect("JSON stdout");
        assert_eq!(
            doc["argv"],
            format!("{} invalidate --all --json", bridge.display())
        );
        assert_eq!(doc["state"], sb.state.display().to_string());
        assert_eq!(doc["workspace"], sb.repo.display().to_string());
        assert_eq!(doc["runtime"], "https://runtime.promptdriven.ai");
        assert_eq!(doc["client"], "/opt/runtime-client");
        assert_eq!(doc["cwd"], sub.display().to_string());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("progress"));
        assert!(!stderr.contains(SECRET), "secret leaked: {stderr}");
    }

    fn real_node_dir() -> Option<PathBuf> {
        let env: BTreeMap<String, String> = std::env::vars().collect();
        match check_node(&env) {
            NodeCheck::Supported { path, .. } => path.parent().map(Path::to_path_buf),
            _ => None,
        }
    }

    #[test]
    fn real_node_stub_bridge_round_trip() {
        let Some(node_dir) = real_node_dir() else {
            eprintln!("skipped: Node.js 22+ is not on PATH");
            return;
        };
        let sb = sandbox();
        let bridge = sb.root.join("stub-bridge.mjs");
        fs::write(
            &bridge,
            format!(
                r#"const [command, ...args] = process.argv.slice(2);
    const pick = (k) => process.env[k] ?? null;
    const doc = {{
      command, args, cwd: process.cwd(),
      env: {{
        PDD_STATE_DIR: pick('PDD_STATE_DIR'),
        PDD_RUNTIME_URL: pick('PDD_RUNTIME_URL'),
        PDD_JIT_WORKSPACE: pick('PDD_JIT_WORKSPACE'),
        PDD_RUNTIME_CLIENT_PATH: pick('PDD_RUNTIME_CLIENT_PATH'),
      }},
    }};
    if (args.includes('--json')) {{
      process.stdout.write(JSON.stringify(doc, null, 2) + '\n');
    }} else {{
      process.stdout.write('Client JIT: 50% compiled, token={SECRET}\n');
    }}
    process.stderr.write('note {SECRET}\n');
    process.exitCode = Number(process.env.STUB_EXIT ?? 0);
    "#
            ),
        )
        .unwrap();
        let mut env = base_env(&sb, &path_with(&node_dir));
        env.insert(
            "PDD_JIT_BRIDGE_PATH".to_string(),
            bridge.display().to_string(),
        );
        env.insert(
            "PDD_RUNTIME_URL".to_string(),
            "http://127.0.0.1:9".to_string(),
        );

        // JSON passthrough, byte for byte, with argv and env.
        let out = run_pdd(
            &[
                "jit",
                "compile",
                "prompts/calc.prompt.md",
                "--operation",
                "add",
                "--force",
                "--provider",
                "claude",
                "--json",
            ],
            &sb.repo,
            &env,
        );
        assert_eq!(
            out.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let doc: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(doc["command"], "compile");
        assert_eq!(
            doc["args"],
            serde_json::json!([
                "prompts/calc.prompt.md",
                "--operation",
                "add",
                "--force",
                "--provider",
                "claude",
                "--json"
            ])
        );
        assert_eq!(doc["env"]["PDD_STATE_DIR"], sb.state.display().to_string());
        assert_eq!(doc["env"]["PDD_RUNTIME_URL"], "http://127.0.0.1:9");
        assert_eq!(
            doc["env"]["PDD_JIT_WORKSPACE"],
            sb.repo.display().to_string()
        );
        assert_eq!(doc["env"]["PDD_RUNTIME_CLIENT_PATH"], Value::Null);
        let pretty = format!("{}\n", serde_json::to_string_pretty(&doc).unwrap());
        assert_eq!(String::from_utf8_lossy(&out.stdout), pretty);
        assert!(!String::from_utf8_lossy(&out.stderr).contains(SECRET));

        // pdd test --jit delegates with Stories; exit code passes through.
        env.insert("STUB_EXIT".to_string(), "3".to_string());
        let out = run_pdd(
            &["test", "--jit", "user_stories/calc.md", "--json"],
            &sb.repo,
            &env,
        );
        assert_eq!(out.status.code(), Some(3));
        let doc: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(doc["command"], "test");
        assert_eq!(
            doc["args"],
            serde_json::json!(["user_stories/calc.md", "--json"])
        );

        // Human output is redacted line by line.
        env.insert("STUB_EXIT".to_string(), "0".to_string());
        let out = run_pdd(&["jit", "status"], &sb.repo, &env);
        assert_eq!(out.status.code(), Some(0));
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.starts_with("Client JIT: 50% compiled"), "{stdout}");
        assert!(!stdout.contains(SECRET), "{stdout}");
        assert!(!String::from_utf8_lossy(&out.stderr).contains(SECRET));
    }
}
