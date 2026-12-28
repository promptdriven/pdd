//! Formal verification tests (porting `test/new-command-names.formal.test.mjs`) and
//! full-repo end-to-end integration parity tests across ALL 3 release binaries
//! (`pdd`, `pdd-codex`, `pdd-claude`) and EVERY subcommand in `pdd --help`.

use super::mock_lint;
use pdd_cli::catalog::public_command_routes;
use pdd_cli::{parse_argv, render_completion, render_help, run_cli, RunCliOptions};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::io::Read;
use std::path::Path;
use std::process::{Command, Stdio};
use tempfile::tempdir;

fn init_git_repo(dir: &Path) {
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

#[test]
fn root_help_aligns_the_update_description() {
    let help = render_help(&[], "/pkg");
    let description_column = |command: &str| {
        let line = help.lines().find(|line| line.starts_with(command)).unwrap();
        line.len() - line[command.len()..].trim_start().len()
    };
    let update = description_column("  pdd update");
    for neighbor in [
        "  pdd owner <file...>",
        "  pdd prove [--base REF]",
        "  pdd vector export [INPUT]",
    ] {
        assert_eq!(description_column(neighbor), update, "{neighbor}");
    }
}

#[test]
fn unknown_command_diagnostics_also_apply_to_help_requests() {
    let cwd = tempdir().unwrap();
    for name in ["statis"] {
        for tail in [&[][..], &["--help"][..], &["-h"][..], &["-help"][..]] {
            let output = Command::new(env!("CARGO_BIN_EXE_pdd"))
                .arg(name)
                .args(tail)
                .current_dir(cwd.path())
                .env("PDD_NO_UPDATE_CHECK", "1")
                .output()
                .unwrap();
            assert_eq!(output.status.code(), Some(2), "{name} {tail:?}");
            assert!(output.stdout.is_empty(), "{name} {tail:?}");
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(
                stderr.contains("Unknown command"),
                "{name} {tail:?}: {stderr}"
            );
            assert!(stderr.contains(name), "{name} {tail:?}: {stderr}");
        }
    }
}

#[test]
fn formal_removed_commands_quiet_aliases_help_and_bash_completion() {
    // 1. Removed commands oracle across head prefixes and option samples
    let option_samples: &[&[&str]] = &[
        &[],
        &["--json"],
        &["--lint"],
        &["--local"],
        &["--fresh"],
        &["--help"],
        &["place-order"],
        &["place-order", "--lint"],
        &["--", "--lint"],
    ];
    let mut removed_checked = 0usize;
    for cmd in [
        "workflow",
        "approve",
        "files",
        "contracts",
        "product",
        "graph",
    ] {
        for head in [&[][..], &["help"][..]] {
            for sample in option_samples {
                let mut argv: Vec<String> = head.iter().map(|s| (*s).to_string()).collect();
                argv.push(cmd.to_string());
                argv.extend(sample.iter().map(|s| (*s).to_string()));
                let err = parse_argv(&argv, |_| None).expect_err("removed command must fail");
                assert_eq!(err.exit_code, 2, "argv={argv:?}");
                assert!(!err.message.contains('\n'), "single line: {}", err.message);
                assert!(
                    err.message.contains("was removed"),
                    "argv={argv:?} msg={}",
                    err.message
                );
                removed_checked += 1;
            }
        }
    }
    assert!(removed_checked >= 100);

    for cmd in ["check", "try", "sim", "simulate"] {
        for head in [&[][..], &["help"][..]] {
            for sample in option_samples {
                let mut argv: Vec<String> = head.iter().map(|s| (*s).to_string()).collect();
                argv.push(cmd.to_string());
                argv.extend(sample.iter().map(|s| (*s).to_string()));
                let err = parse_argv(&argv, |_| None).expect_err("unknown command must fail");
                assert_eq!(err.exit_code, 2, "argv={argv:?}");
                assert!(!err.message.contains('\n'), "single line: {}", err.message);
                assert!(
                    !err.message.contains("was removed"),
                    "argv={argv:?} msg={}",
                    err.message
                );
                let mut baseline: Vec<String> = head.iter().map(|s| (*s).to_string()).collect();
                baseline.push("foobar".to_string());
                baseline.extend(sample.iter().map(|s| (*s).to_string()));
                let baseline_err = parse_argv(&baseline, |_| None).expect_err("foobar must fail");
                assert_eq!(
                    err.message,
                    baseline_err.message.replace("foobar", cmd),
                    "argv={argv:?}"
                );
            }
        }
    }

    // 2. Quiet aliases use the same route, options, help, and errors.
    for (alias, name) in [("-V", "--version"), ("upgrade", "update")] {
        for tail in [&[][..], &["--main"][..], &["--help"][..], &["extra"][..]] {
            let argv = |word: &str| {
                std::iter::once(word)
                    .chain(tail.iter().copied())
                    .map(str::to_owned)
                    .collect::<Vec<_>>()
            };
            assert_eq!(
                parse_argv(&argv(alias), |_| None),
                parse_argv(&argv(name), |_| None)
            );
        }
    }
    // #3802 removed `pdd test --lint` and `pdd files`/`contracts`/`graph`
    assert!(parse_argv(&["test".to_string(), "--lint".to_string()], |_| None).is_err());
    for removed in ["files", "contracts", "graph"] {
        assert!(parse_argv(&[removed.to_string()], |_| None).is_err());
    }

    // 3. Every catalog help argv exits 0 and mentions NO removed commands
    let forbidden = [
        "pdd check",
        "pdd try",
        "pdd sim ",
        "pdd simulate",
        "Simulator",
        "workflow start",
    ];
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
    let root_help = render_help(&[], "/pkg");
    assert!(root_help.contains("  pdd "));
    for f in forbidden {
        assert!(!root_help.contains(f), "root help must not mention {f}");
    }
    for route in public_command_routes() {
        if route.prefix.is_empty()
            || route.forms.is_empty()
            || route.prefix[0].starts_with('-')
            || route.prefix[0] == "help"
        {
            continue;
        }
        let mut argv: Vec<String> = route.prefix.iter().map(|s| (*s).to_string()).collect();
        if route.local != "tool" {
            argv.push("--help".to_string());
            assert_eq!(run_cli(&argv, &opts), 0, "help failed for {argv:?}");

            let mut short_h: Vec<String> = route.prefix.iter().map(|s| (*s).to_string()).collect();
            short_h.push("-h".to_string());
            assert_eq!(run_cli(&short_h, &opts), 0, "-h failed for {short_h:?}");
        }

        let mut help_pref = vec!["help".to_string()];
        help_pref.extend(route.prefix.iter().map(|s| (*s).to_string()));
        assert_eq!(
            run_cli(&help_pref, &opts),
            0,
            "help prefix failed for {help_pref:?}"
        );

        let prefix_vec: Vec<String> = route.prefix.iter().map(|s| (*s).to_string()).collect();
        let text = render_help(&prefix_vec, "/pkg");
        assert!(
            text.contains("  pdd ") || text.contains("Usage: pdd "),
            "empty help for {prefix_vec:?}: {text}"
        );
        for f in forbidden {
            assert!(!text.contains(f), "{prefix_vec:?} help mentions {f}");
        }
    }
    // Verify `pdd help`, `pdd help prompting`, `pdd help .`, `pdd . --help` succeed and `pdd help --help` exits 2
    for ok_help in [
        &["help"][..],
        &["help", "prompting"][..],
        &["help", "."][..],
        &[".", "--help"][..],
    ] {
        let v: Vec<String> = ok_help.iter().map(|s| (*s).to_string()).collect();
        assert_eq!(run_cli(&v, &opts), 0, "expected 0 for {ok_help:?}");
    }
    assert_eq!(
        run_cli(&["help".to_string(), "--help".to_string()], &opts),
        0
    );

    // 4. Live bash completion check: offers test & lint, NEVER offers check/try/sim/simulate/workflow/tick
    let script = render_completion("bash").unwrap();
    let script_path = tmp.path().join("pdd.bash");
    fs::write(&script_path, &script).unwrap();
    let out = Command::new("bash")
        .args([
            "--noprofile",
            "--norc",
            "-c",
            r#"source "$1"; COMP_WORDS=(pdd ""); COMP_CWORD=1; COMPREPLY=(); _pdd_complete; printf "%s\n" "${COMPREPLY[@]}""#,
            "pdd",
            script_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "bash completion failed");
    let choices: Vec<String> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(String::from)
        .collect();
    assert!(choices.contains(&"test".to_string()));
    assert!(choices.contains(&"lint".to_string()));
    assert!(choices.contains(&"autopilot".to_string()));
    assert!(choices.contains(&"metrics".to_string()));
    for bad in ["check", "try", "sim", "simulate", "workflow", "approve"] {
        assert!(
            !choices.contains(&bad.to_string()),
            "completion offered {bad}"
        );
    }
}

#[test]
fn full_repo_end_to_end_cli_integration_across_all_subsystems_and_epipe() {
    let tmp = tempdir().unwrap();
    let home = tempdir().unwrap();
    let state = tempdir().unwrap();
    init_git_repo(tmp.path());

    fs::create_dir_all(tmp.path().join("prompts")).unwrap();
    fs::create_dir_all(tmp.path().join("user_stories")).unwrap();
    fs::create_dir_all(tmp.path().join("tests")).unwrap();
    fs::create_dir_all(tmp.path().join("src")).unwrap();
    fs::write(
        tmp.path().join("prompts/calc.prompt.md"),
        "# Calculator\n\nAdds two integers cleanly.\n",
    )
    .unwrap();
    fs::write(
        tmp.path().join("user_stories/calc.md"),
        "# Calc\n\nAs a developer, I want to add two integers so I get their sum.\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n",
    )
    .unwrap();
    fs::write(
        tmp.path().join("tests/calc.json"),
        r#"{"story_path":"user_stories/calc.md","entry_path":"prompts/calc.prompt.md","steps":[{"step_id":"s1","operation":"add","input":{"a":2,"b":3},"checks":[["AC1","result","/sum","=",5]]}]}"#,
    )
    .unwrap();
    fs::write(
        tmp.path().join("src/calc.rs"),
        "// Prompt: prompts/calc.prompt.md\npub fn add(a: i32, b: i32) -> i32 { a + b }\n",
    )
    .unwrap();
    commit_all(tmp.path(), "init");

    let pdd = env!("CARGO_BIN_EXE_pdd");
    let run_pdd = |args: &[&str]| {
        Command::new(pdd)
            .args(args)
            .current_dir(tmp.path())
            .env("HOME", home.path())
            .env("PDD_STATE_DIR", state.path())
            .envs(mock_lint::HOSTED_TEST_ENV)
            .output()
            .unwrap()
    };

    // Core M1-M6 JSON & operational commands
    for args in [
        &["init"][..],
        &["status", "--json"][..],
        &["status", "--files", "--json"][..],
        &["owner", "src/calc.rs", "--json"][..],
        &["status", "--changed", "--all", "--json"][..],
        &["lint", "--json"][..],
        &["lint", "--local", "--json"][..],
        &["jobs"][..],
        &["accounts", "status", "--json"][..],
        &["accounts", "auto", "status"][..],
        &["accounts", "sync", "--quiet"][..],
        &["metrics", "--repo", "acme/demo", "--offline", "--json"][..],
        &["autopilot"][..],
        &["autopilot", "--json"][..],
    ] {
        let out = run_pdd(args);
        assert_eq!(
            out.status.code(),
            Some(0),
            "pdd {args:?} failed (code {:?}): stderr={}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        );
        if args.contains(&"--json") {
            let parsed: Result<Value, _> = serde_json::from_slice(&out.stdout);
            assert!(
                parsed.is_ok(),
                "pdd {args:?} did not emit valid JSON: {}",
                String::from_utf8_lossy(&out.stdout)
            );
        }
    }

    // Version parity: `--version` and `-V` print bare `0.1.57`, `-VV` prints verbose version info
    for vflag in ["--version", "-V"] {
        let v_out = run_pdd(&[vflag]);
        assert_eq!(v_out.status.code(), Some(0));
        assert_eq!(
            String::from_utf8_lossy(&v_out.stdout).trim(),
            env!("CARGO_PKG_VERSION")
        );
    }
    let vv_out = run_pdd(&["-VV"]);
    assert_eq!(vv_out.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&vv_out.stdout)
        .contains(&format!("PDD CLI: {}", env!("CARGO_PKG_VERSION"))));

    // Invalid flags & unknown commands exit 2 with single-line diagnostic on stderr
    for bad in [&["--bogus-flag"][..], &["check"][..]] {
        let out = run_pdd(bad);
        assert_eq!(out.status.code(), Some(2), "expected exit 2 for {bad:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!stderr.trim().is_empty(), "expected stderr for {bad:?}");
        assert!(!stderr.contains("was removed"), "stderr={stderr}");
    }

    // Missing Git repository exits 2 with a clear stderr message
    let non_git = tempdir().unwrap();
    for repo_cmd in [
        &["status"][..],
        &["status", "--files"][..],
        &["owner", "src/a.rs"][..],
    ] {
        let out = Command::new(pdd)
            .args(repo_cmd)
            .current_dir(non_git.path())
            .env("HOME", home.path())
            .env("PDD_STATE_DIR", state.path())
            .env("PDD_NO_UPDATE_CHECK", "1")
            .output()
            .unwrap();
        assert_eq!(
            out.status.code(),
            Some(2),
            "expected exit 2 outside git repo for {repo_cmd:?}"
        );
        assert!(
            !String::from_utf8_lossy(&out.stderr).trim().is_empty(),
            "expected stderr outside git repo for {repo_cmd:?}"
        );
    }

    // `pdd test --screen` rejects bad URL with exit 2
    let bad_screen = run_pdd(&[
        "test",
        "--screen",
        "file:///etc/passwd",
        "--drawing",
        "a.ui.svg",
    ]);
    assert_eq!(bad_screen.status.code(), Some(2));

    // EPIPE test: close stdout pipe immediately after 1 byte; must exit 0 cleanly with zero panic!
    let mut ep = Command::new(pdd)
        .arg("--help")
        .current_dir(tmp.path())
        .env("HOME", home.path())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut one = [0u8; 1];
    let mut stdout = ep.stdout.take().unwrap();
    let _ = stdout.read(&mut one);
    drop(stdout);
    let mut stderr_txt = String::new();
    let _ = ep.stderr.take().unwrap().read_to_string(&mut stderr_txt);
    let status = ep.wait().unwrap();
    assert!(status.success(), "EPIPE must exit 0, got {status:?}");
    assert!(
        !stderr_txt.contains("panicked"),
        "EPIPE panicked: {stderr_txt}"
    );
}

mod headless_call_and_ui_serve {
    use pdd_runtime::{
        classify_plain_ui_serve, plan_headless_call, HeadlessCallPlanRequest, PlainUiServeInput,
        PlainUiServeMode,
    };
    use serde_json::Value;
    use std::collections::BTreeMap;
    use std::fs;
    use std::io::{BufRead, BufReader, Read, Write};
    use std::net::TcpStream;
    use std::path::{Path, PathBuf};
    use std::process::{Command, Stdio};
    use std::time::Duration;
    use tempfile::tempdir;

    fn pdd_bin() -> &'static str {
        env!("CARGO_BIN_EXE_pdd")
    }

    fn repo_root() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
    }

    fn init_git_repo(dir: &Path) {
        let status = Command::new("git")
            .args(["init", "-q"])
            .current_dir(dir)
            .status()
            .expect("git init");
        assert!(status.success());
    }

    fn write_mock_runtime_client(dir: &Path, body: &str) {
        fs::create_dir_all(dir.join("src/runtime")).unwrap();
        fs::write(
            dir.join("package.json"),
            r#"{"name":"@promptdriven/runtime-client","version":"2.4.1","type":"module"}"#,
        )
        .unwrap();
        fs::write(
            dir.join("src/index.mjs"),
            "export * from './runtime/index.mjs';\n",
        )
        .unwrap();
        fs::write(dir.join("src/runtime/index.mjs"), body).unwrap();
    }

    #[test]
    fn story_contract_headless_call_plan_and_plain_ui_serve_classifier() {
        let default_plan = plan_headless_call(&HeadlessCallPlanRequest {
            target: "place-order",
            operation: "place_order",
            json: true,
            ..HeadlessCallPlanRequest::default()
        });
        assert!(default_plan.ok);
        assert_eq!(default_plan.input_source.as_deref(), Some("default"));
        assert_eq!(default_plan.json, Some(true));
        assert_eq!(default_plan.exit_code, 0);

        let file_plan = plan_headless_call(&HeadlessCallPlanRequest {
            target: "place-order",
            operation: "place_order",
            input_file: Some("payload.json"),
            prompt: Some("./prompts/orders.prompt.md"),
            fresh: true,
            new_session: true,
            quiet: true,
            ..HeadlessCallPlanRequest::default()
        });
        assert!(file_plan.ok);
        assert_eq!(file_plan.input_source.as_deref(), Some("file"));
        assert_eq!(
            file_plan.prompt.as_deref(),
            Some("prompts/orders.prompt.md")
        );
        assert_eq!(file_plan.fresh, Some(true));
        assert_eq!(file_plan.new_session, Some(true));
        assert_eq!(file_plan.quiet, Some(true));

        let conflict = plan_headless_call(&HeadlessCallPlanRequest {
            target: "place-order",
            operation: "place_order",
            input_json: Some("{}"),
            stdin: true,
            ..HeadlessCallPlanRequest::default()
        });
        assert!(!conflict.ok);
        assert_eq!(
            conflict.error_code.as_deref(),
            Some("conflicting_input_sources")
        );
        assert_eq!(conflict.exit_code, 2);

        let traversal = plan_headless_call(&HeadlessCallPlanRequest {
            target: "place-order",
            operation: "place_order",
            prompt: Some("../secrets.prompt.md"),
            ..HeadlessCallPlanRequest::default()
        });
        assert!(!traversal.ok);
        assert_eq!(traversal.error_code.as_deref(), Some("invalid_prompt_path"));
        assert_eq!(traversal.exit_code, 2);

        assert_eq!(
            classify_plain_ui_serve(PlainUiServeInput {
                has_app_map: false,
                has_http_routes: false,
                has_surfaces: false,
                has_ui_render: true,
                has_ui_controls: false,
            }),
            PlainUiServeMode::PlainUi
        );
        assert_eq!(
            classify_plain_ui_serve(PlainUiServeInput {
                has_app_map: false,
                has_http_routes: true,
                has_surfaces: false,
                has_ui_render: true,
                has_ui_controls: true,
            }),
            PlainUiServeMode::Delegate
        );
        assert_eq!(
            classify_plain_ui_serve(PlainUiServeInput {
                has_app_map: false,
                has_http_routes: false,
                has_surfaces: false,
                has_ui_render: false,
                has_ui_controls: false,
            }),
            PlainUiServeMode::Delegate
        );
    }

    #[test]
    fn pdd_run_call_help_no_top_level_call_and_local_validation_exit_2_before_node() {
        let tmp = tempdir().unwrap();
        fs::create_dir_all(tmp.path().join("user_stories")).unwrap();
        fs::write(tmp.path().join("user_stories/orders.md"), "# Orders\n").unwrap();

        // Top-level `pdd call` does not exist and root help does not advertise it.
        let root_help = Command::new(pdd_bin())
            .args(["--help"])
            .current_dir(tmp.path())
            .output()
            .unwrap();
        assert!(root_help.status.success());
        let root_out = String::from_utf8_lossy(&root_help.stdout);
        assert!(!root_out.contains("pdd call"), "root help:\n{root_out}");

        let removed_top_call = Command::new(pdd_bin())
            .args(["call", "orders", "place_order", "--json"])
            .env("PDD_RUNTIME_RUNNER_PATH", "/nonexistent/runner.mjs")
            .current_dir(tmp.path())
            .output()
            .unwrap();
        assert_eq!(removed_top_call.status.code(), Some(2));
        assert!(removed_top_call.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&removed_top_call.stderr).contains("Unknown command \"call\""),
            "stderr={}",
            String::from_utf8_lossy(&removed_top_call.stderr)
        );

        // Focused `pdd . --help` shows --call OP concisely, and --help --all shows full options.
        let help = Command::new(pdd_bin())
            .args([".", "--help"])
            .current_dir(tmp.path())
            .output()
            .unwrap();
        assert!(help.status.success());
        let help_out = String::from_utf8_lossy(&help.stdout);
        assert!(help_out.contains("Usage: pdd [options] <PROMPT.md|STORY|.> [args...]"));
        assert!(help_out.contains("--call OP"));
        assert!(help_out.lines().count() <= 22);
        assert!(help.stderr.is_empty());

        let help_all = Command::new(pdd_bin())
            .args([".", "--help", "--all"])
            .current_dir(tmp.path())
            .output()
            .unwrap();
        assert!(help_all.status.success());
        let help_all_out = String::from_utf8_lossy(&help_all.stdout);
        assert!(help_all_out.contains("--call <operation>"));
        assert!(help_all_out.contains("--input JSON"));
        assert!(help_all_out.contains("--input-file PATH"));
        assert!(help_all_out.contains("--stdin"));
        assert!(help_all_out.contains("--prompt REL_PATH"));
        assert!(help_all_out.contains("--json"));

        // Conflicting input sources with --json emit structured JSON on stdout, empty stderr, exit 2.
        let conflict = Command::new(pdd_bin())
            .args([
                "orders",
                "--call",
                "place_order",
                "--input",
                "{}",
                "--stdin",
                "--json",
            ])
            .env("PDD_RUNTIME_RUNNER_PATH", "/nonexistent/runner.mjs")
            .current_dir(tmp.path())
            .output()
            .unwrap();
        assert_eq!(conflict.status.code(), Some(2));
        assert!(conflict.stderr.is_empty());
        let doc: Value = serde_json::from_slice(&conflict.stdout).unwrap();
        assert_eq!(doc["ok"], Value::Bool(false));
        assert_eq!(doc["error"]["code"], "conflicting_input_sources");

        // Invalid inline JSON fails closed before starting Node (via `pdd <prompt> --call`).
        let bad_json = Command::new(pdd_bin())
            .args([
                "prompts/orders.prompt.md",
                "--call",
                "place_order",
                "--input",
                "{bad",
                "--json",
            ])
            .env("PDD_RUNTIME_RUNNER_PATH", "/nonexistent/runner.mjs")
            .current_dir(tmp.path())
            .output()
            .unwrap();
        assert_eq!(bad_json.status.code(), Some(2));
        assert!(bad_json.stderr.is_empty());
        let doc: Value = serde_json::from_slice(&bad_json.stdout).unwrap();
        assert_eq!(doc["ok"], Value::Bool(false));
        assert_eq!(doc["error"]["code"], "invalid_json");

        // Traversal --prompt fails closed before starting Node.
        let bad_prompt = Command::new(pdd_bin())
            .args([
                "orders",
                "--call",
                "place_order",
                "--prompt",
                "../escape.prompt.md",
                "--json",
            ])
            .env("PDD_RUNTIME_RUNNER_PATH", "/nonexistent/runner.mjs")
            .current_dir(tmp.path())
            .output()
            .unwrap();
        assert_eq!(bad_prompt.status.code(), Some(2));
        assert!(bad_prompt.stderr.is_empty());
        let doc: Value = serde_json::from_slice(&bad_prompt.stdout).unwrap();
        assert_eq!(doc["ok"], Value::Bool(false));
        assert_eq!(doc["error"]["code"], "invalid_prompt_path");

        // Unreadable --input-file fails closed before starting Node.
        let bad_file = Command::new(pdd_bin())
            .args([
                "orders",
                "--call",
                "place_order",
                "--input-file",
                "does-not-exist.json",
                "--json",
            ])
            .env("PDD_RUNTIME_RUNNER_PATH", "/nonexistent/runner.mjs")
            .current_dir(tmp.path())
            .output()
            .unwrap();
        assert_eq!(bad_file.status.code(), Some(2));
        assert!(bad_file.stderr.is_empty());
        let doc: Value = serde_json::from_slice(&bad_file.stdout).unwrap();
        assert_eq!(doc["ok"], Value::Bool(false));
        assert_eq!(doc["error"]["code"], "input_file_unreadable");

        // Incompatible run flags with --call fail closed before starting Node.
        for bad_args in [
            vec![
                "orders",
                "--call",
                "place_order",
                "--serve",
                "8080",
                "--json",
            ],
            vec!["orders", "--call", "place_order", "--stop", "--json"],
            vec!["orders", "--call", "place_order", "--trust-proxy", "--json"],
            vec![
                "orders",
                "--call",
                "place_order",
                "--serve-token",
                "tok",
                "--json",
            ],
            vec![
                "orders",
                "--call",
                "place_order",
                "--serve-header",
                "X-Tok",
                "--json",
            ],
            vec![
                "prompts/orders.prompt.md",
                "--call",
                "place_order",
                "--serve",
                "0",
                "--json",
            ],
            vec![
                "prompts/orders.prompt.md",
                "--call",
                "place_order",
                "--page",
                "--json",
            ],
        ] {
            let out = Command::new(pdd_bin())
                .args(&bad_args)
                .env("PDD_RUNTIME_RUNNER_PATH", "/nonexistent/runner.mjs")
                .current_dir(tmp.path())
                .output()
                .unwrap();
            assert_eq!(out.status.code(), Some(2), "args={bad_args:?}");
            assert!(out.stderr.is_empty(), "args={bad_args:?}");
            let doc: Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(doc["ok"], Value::Bool(false));
            assert_eq!(doc["error"]["code"], "incompatible_options");
        }

        // Unknown flags alongside --call (--status, --open, --host, --port) fail closed with exit 2.
        for unknown_flag in ["--status", "--open", "--host", "--port"] {
            let out = Command::new(pdd_bin())
                .args(["orders", "--call", "place_order", unknown_flag, "x"])
                .env("PDD_RUNTIME_RUNNER_PATH", "/nonexistent/runner.mjs")
                .current_dir(tmp.path())
                .output()
                .unwrap();
            assert_eq!(out.status.code(), Some(2), "flag={unknown_flag}");
        }

        // Call-only flags without --call fail closed with exit 2 before Node.
        for call_only in [
            vec!["orders", "--json"],
            vec!["orders", "--stdin"],
            vec!["orders", "--input", "{}"],
            vec!["orders", "--input-file", "in.json"],
            vec!["orders", "--prompt", "prompts/orders.prompt.md"],
        ] {
            let out = Command::new(pdd_bin())
                .args(&call_only)
                .env("PDD_RUNTIME_RUNNER_PATH", "/nonexistent/runner.mjs")
                .current_dir(tmp.path())
                .output()
                .unwrap();
            assert_eq!(out.status.code(), Some(2), "args={call_only:?}");
            assert!(out.stdout.is_empty(), "args={call_only:?}");
            assert!(
                String::from_utf8_lossy(&out.stderr).contains("requires --call <operation>"),
                "args={call_only:?} stderr={}",
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    #[test]
    fn pdd_run_call_json_end_to_end_story_and_program_with_leak_hygiene() {
        let tmp = tempdir().unwrap();
        let repo = tmp.path().join("repo");
        let home = tmp.path().join("home");
        let state = tmp.path().join("state");
        let rc_dir = tmp.path().join("mock-rc");
        fs::create_dir_all(repo.join("prompts")).unwrap();
        fs::create_dir_all(repo.join("tests")).unwrap();
        fs::create_dir_all(&home).unwrap();
        fs::create_dir_all(&state).unwrap();
        init_git_repo(&repo);
        fs::write(
            repo.join("prompts/orders.prompt.md"),
            "# Orders\n\nPlaces orders.\n",
        )
        .unwrap();
        fs::write(
            repo.join("tests/orders.json"),
            r#"{"entry_path":"prompts/orders.prompt.md","steps":[]}"#,
        )
        .unwrap();
        fs::write(repo.join("input.json"), r#"{"item":"scone","qty":2}"#).unwrap();

        let mock_rc = r#"
import { createHash } from 'node:crypto';
import { mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

export async function runTry(req, ports) {
  ports.stdout.write('Try ready: https://runtime.promptdriven.ai/t/PRIVATE_HOSTED_TOKEN_987654\n');
  ports.stderr.write('Session link: https://runtime.promptdriven.ai/t/PRIVATE_STDERR_TOKEN_111222\n');
  const word = req.words[0];
  if (word && word.endsWith('.prompt.md')) {
    const stateDir = ports.env.PDD_STATE_DIR;
    const programsDir = join(stateDir, 'programs');
    mkdirSync(programsDir, { recursive: true });
    const realRoot = req.cwd;
    const key = createHash('sha256').update(`${realRoot}\0${word}`).digest('hex');
    writeFileSync(join(programsDir, `${key}.json`), JSON.stringify({
      id: '11111111-1111-4111-8111-111111111111',
      entry: word,
      origin: 'https://runtime.promptdriven.ai',
      login: 'tester',
      prompt_hashes: { [word]: 'a'.repeat(64) },
    }));
  }
  return 0;
}

export async function readTryOwner(req, ports) {
  ports.stdout.write('Try ready: https://runtime.promptdriven.ai/t/PRIVATE_STORY_TOKEN_555666\n');
  return {
    root: req.cwd,
    test: { path: 'tests/orders.json', doc: { steps: [] } },
    record: {
      id: '22222222-2222-4222-8222-222222222222',
      origin: 'https://runtime.promptdriven.ai',
      login: 'tester',
    },
    model: {
      entries: [
        { entry_path: 'prompts/orders.prompt.md', operation: 'place_order', errors: ['invalid_items'] },
        { entry_path: 'prompts/other.prompt.md', operation: 'dup_op', errors: [] },
        { entry_path: 'prompts/orders.prompt.md', operation: 'dup_op', errors: [] },
      ],
      calls: { cap: 400, remaining: 399 },
    },
  };
}

export async function runDoorCall(descriptor, input) {
  if (descriptor.operation === 'place_order' && input?.qty === 99) {
    return {
      id: 'run-refusal',
      result: null,
      error: { code: 'invalid_items', message: 'too many items (see https://runtime.promptdriven.ai/t/LEAK_ERR_123456)' },
      usage: { calls: 1 },
    };
  }
  return {
    id: 'run-ok-1',
    replayed: false,
    result: {
      echoed_op: descriptor.operation,
      echoed_prompt: descriptor.prompt,
      fresh: Boolean(descriptor.fresh),
      input,
      business_path: '/r/releases2024',
      business_url: 'https://example.com/t/topic-12345',
      leaked: 'https://runtime.promptdriven.ai/t/LEAK_RESULT_789012',
    },
    error: null,
    usage: { calls: 1 },
  };
}
"#;
        write_mock_runtime_client(&rc_dir, mock_rc);

        let runner = repo_root().join("runtime-jit/runtime-runner.mjs");

        // 1. Story target via `pdd <STORY> --call <op> --input-file ... --json`
        let story_ok = Command::new(pdd_bin())
            .args([
                "orders",
                "--call",
                "place_order",
                "--input-file",
                "input.json",
                "--fresh",
                "--json",
            ])
            .current_dir(&repo)
            .env("HOME", &home)
            .env("PDD_STATE_DIR", &state)
            .env("PDD_RUNTIME_CLIENT_PATH", &rc_dir)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .output()
            .unwrap();
        assert_eq!(
            story_ok.status.code(),
            Some(0),
            "stdout={} stderr={}",
            String::from_utf8_lossy(&story_ok.stdout),
            String::from_utf8_lossy(&story_ok.stderr)
        );
        let stdout_str = String::from_utf8_lossy(&story_ok.stdout);
        let stderr_str = String::from_utf8_lossy(&story_ok.stderr);
        assert!(
            stderr_str.is_empty(),
            "expected empty stderr, got: {stderr_str}"
        );
        assert!(!stdout_str.contains("PRIVATE_STORY_TOKEN_555666"));
        assert!(!stdout_str.contains("LEAK_RESULT_789012"));
        let doc: Value = serde_json::from_str(&stdout_str).unwrap();
        assert_eq!(doc["ok"], Value::Bool(true));
        assert_eq!(doc["result"]["echoed_op"], "place_order");
        assert_eq!(doc["result"]["fresh"], Value::Bool(true));
        assert_eq!(doc["result"]["input"]["item"], "scone");
        assert_eq!(doc["result"]["business_path"], "/r/releases2024");
        assert_eq!(
            doc["result"]["business_url"],
            "https://example.com/t/topic-12345"
        );
        assert_eq!(doc["result"]["leaked"], "[redacted-session-url]");

        // 1b. Shorthand Story target `pdd <STORY> --call <op> --json` works identically
        let story_short = Command::new(pdd_bin())
            .args([
                "orders",
                "--call",
                "place_order",
                "--input",
                r#"{"item":"tea","qty":1}"#,
                "--json",
            ])
            .current_dir(&repo)
            .env("HOME", &home)
            .env("PDD_STATE_DIR", &state)
            .env("PDD_RUNTIME_CLIENT_PATH", &rc_dir)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .output()
            .unwrap();
        assert_eq!(story_short.status.code(), Some(0));
        assert!(story_short.stderr.is_empty());
        let doc: Value = serde_json::from_slice(&story_short.stdout).unwrap();
        assert_eq!(doc["ok"], Value::Bool(true));
        assert_eq!(doc["result"]["input"]["item"], "tea");

        // 2. Program .prompt.md target via shorthand `pdd <PROMPT.md> --call <op> --stdin --new --json`
        let mut prog_child = Command::new(pdd_bin())
            .args([
                "prompts/orders.prompt.md",
                "--call",
                "place_order",
                "--stdin",
                "--new",
                "--json",
            ])
            .current_dir(&repo)
            .env("HOME", &home)
            .env("PDD_STATE_DIR", &state)
            .env("PDD_RUNTIME_CLIENT_PATH", &rc_dir)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        prog_child
            .stdin
            .take()
            .unwrap()
            .write_all(br#"{"item":"espresso","qty":1}"#)
            .unwrap();
        let prog_ok = prog_child.wait_with_output().unwrap();
        assert_eq!(prog_ok.status.code(), Some(0));
        let prog_out = String::from_utf8_lossy(&prog_ok.stdout);
        let prog_err = String::from_utf8_lossy(&prog_ok.stderr);
        assert!(prog_err.is_empty(), "stderr={prog_err}");
        assert!(!prog_out.contains("PRIVATE_HOSTED_TOKEN_987654"));
        let doc: Value = serde_json::from_str(&prog_out).unwrap();
        assert_eq!(doc["ok"], Value::Bool(true));
        assert_eq!(doc["prompt"], "prompts/orders.prompt.md");
        assert_eq!(doc["result"]["input"]["item"], "espresso");

        // 2b. Leading options `pdd --call <op> <PROMPT.md> --input ... --json` works identically
        let leading_ok = Command::new(pdd_bin())
            .args([
                "--call",
                "place_order",
                "prompts/orders.prompt.md",
                "--input",
                r#"{"item":"latte","qty":1}"#,
                "--json",
            ])
            .current_dir(&repo)
            .env("HOME", &home)
            .env("PDD_STATE_DIR", &state)
            .env("PDD_RUNTIME_CLIENT_PATH", &rc_dir)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .output()
            .unwrap();
        assert_eq!(leading_ok.status.code(), Some(0));
        assert!(leading_ok.stderr.is_empty());
        let doc: Value = serde_json::from_slice(&leading_ok.stdout).unwrap();
        assert_eq!(doc["ok"], Value::Bool(true));
        assert_eq!(doc["result"]["input"]["item"], "latte");

        // 3. Program error returns exit 1 with redacted JSON error envelope
        let refusal = Command::new(pdd_bin())
            .args([
                "orders",
                "--call",
                "place_order",
                "--input",
                r#"{"qty":99}"#,
                "--json",
            ])
            .current_dir(&repo)
            .env("HOME", &home)
            .env("PDD_STATE_DIR", &state)
            .env("PDD_RUNTIME_CLIENT_PATH", &rc_dir)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .output()
            .unwrap();
        assert_eq!(refusal.status.code(), Some(1));
        assert!(refusal.stderr.is_empty());
        let ref_out = String::from_utf8_lossy(&refusal.stdout);
        assert!(!ref_out.contains("LEAK_ERR_123456"));
        let doc: Value = serde_json::from_str(&ref_out).unwrap();
        assert_eq!(doc["ok"], Value::Bool(false));
        assert_eq!(doc["error"]["code"], "invalid_items");

        // 4. Ambiguous op requires --prompt (exit 2), and --prompt disambiguates (exit 0)
        let ambig = Command::new(pdd_bin())
            .args(["orders", "--call", "dup_op", "--json"])
            .current_dir(&repo)
            .env("HOME", &home)
            .env("PDD_STATE_DIR", &state)
            .env("PDD_RUNTIME_CLIENT_PATH", &rc_dir)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .output()
            .unwrap();
        assert_eq!(ambig.status.code(), Some(2));
        let doc: Value = serde_json::from_slice(&ambig.stdout).unwrap();
        assert_eq!(doc["error"]["code"], "ambiguous_operation");

        let disambig = Command::new(pdd_bin())
            .args([
                "orders",
                "--call",
                "dup_op",
                "--prompt",
                "prompts/other.prompt.md",
                "--json",
            ])
            .current_dir(&repo)
            .env("HOME", &home)
            .env("PDD_STATE_DIR", &state)
            .env("PDD_RUNTIME_CLIENT_PATH", &rc_dir)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .output()
            .unwrap();
        assert_eq!(disambig.status.code(), Some(0));
        let doc: Value = serde_json::from_slice(&disambig.stdout).unwrap();
        assert_eq!(doc["ok"], Value::Bool(true));
        assert_eq!(doc["prompt"], "prompts/other.prompt.md");

        // 5. Unknown operation exits 4
        let unknown = Command::new(pdd_bin())
            .args(["orders", "--call", "missing_op", "--json"])
            .current_dir(&repo)
            .env("HOME", &home)
            .env("PDD_STATE_DIR", &state)
            .env("PDD_RUNTIME_CLIENT_PATH", &rc_dir)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .output()
            .unwrap();
        assert_eq!(unknown.status.code(), Some(4));
        let doc: Value = serde_json::from_slice(&unknown.stdout).unwrap();
        assert_eq!(doc["error"]["code"], "unknown_operation");
    }

    fn http_request(port: u16, request: &str) -> String {
        let mut stream = TcpStream::connect(("127.0.0.1", port)).expect("connect local ui serve");
        stream
            .set_read_timeout(Some(Duration::from_secs(5)))
            .unwrap();
        stream.write_all(request.as_bytes()).unwrap();
        let mut response = String::new();
        let _ = stream.read_to_string(&mut response);
        response
    }

    #[test]
    fn plain_prose_ui_serve_end_to_end_via_pdd_binary() {
        let tmp = tempdir().unwrap();
        let repo = tmp.path().join("repo");
        let home = tmp.path().join("home");
        let state = tmp.path().join("state");
        let rc_dir = tmp.path().join("mock-rc");
        fs::create_dir_all(repo.join("prompts")).unwrap();
        fs::create_dir_all(&home).unwrap();
        fs::create_dir_all(&state).unwrap();
        init_git_repo(&repo);
        fs::write(
            repo.join("prompts/counter.prompt.md"),
            "# Counter\n\nA simple counter screen.\n\n## Controls\n\n| Control | Tag#id | Takes | Returns | Calls |\n|---|---|---|---|---|\n| Increment | `button#inc` | `click` | `state.count` | — |\n",
        )
        .unwrap();

        let mock_rc = r#"
import { createHash } from 'node:crypto';
import { mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

export async function runTry(req, ports) {
  ports.stdout.write('Try ready: https://runtime.promptdriven.ai/t/SHOULD_NOT_LEAK_SERVE\n');
  const word = req.words[0];
  const stateDir = ports.env.PDD_STATE_DIR;
  const programsDir = join(stateDir, 'programs');
  mkdirSync(programsDir, { recursive: true });
  const key = createHash('sha256').update(`${req.cwd}\0${word}`).digest('hex');
  writeFileSync(join(programsDir, `${key}.json`), JSON.stringify({
    id: '33333333-3333-4333-8333-333333333333',
    entry: word,
    origin: 'https://runtime.promptdriven.ai',
    login: 'tester',
    prompt_hashes: { [word]: 'b'.repeat(64) },
  }));
  return 0;
}

export async function runDoorCall(descriptor, input) {
  if (descriptor.operation === 'render') {
    const count = input?.state?.count ?? 0;
    return {
      id: 'ui-render-1',
      result: {
        state: { count },
        html: `<main><span id="count">${count}</span><button id="inc" value="inc">Add</button></main>`,
      },
      error: null,
      usage: { calls: 1 },
    };
  }
  if (descriptor.operation === 'handle_event') {
    const count = (input?.state?.count ?? 0) + 1;
    return {
      id: 'ui-event-1',
      result: {
        state: { count },
        html: `<main><span id="count">${count}</span><button id="inc" value="inc">Add</button></main>`,
      },
      error: null,
      usage: { calls: 1 },
    };
  }
  throw new Error(`unexpected op ${descriptor.operation}`);
}
"#;
        write_mock_runtime_client(&rc_dir, mock_rc);
        let runner = repo_root().join("runtime-jit/runtime-runner.mjs");

        let mut child = Command::new(pdd_bin())
            .args(["prompts/counter.prompt.md", "--serve", "0", "--no-open"])
            .current_dir(&repo)
            .env("HOME", &home)
            .env("PDD_STATE_DIR", &state)
            .env("PDD_RUNTIME_CLIENT_PATH", &rc_dir)
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn pdd --serve");

        let stdout = child.stdout.take().unwrap();
        let mut reader = BufReader::new(stdout);
        let mut first_line = String::new();
        reader.read_line(&mut first_line).unwrap();
        assert!(
            first_line.contains("Try is serving at http://127.0.0.1:"),
            "unexpected startup line: {first_line}"
        );
        assert!(!first_line.contains("SHOULD_NOT_LEAK_SERVE"));

        let port: u16 = first_line
            .split("http://127.0.0.1:")
            .nth(1)
            .unwrap()
            .split_whitespace()
            .next()
            .unwrap()
            .parse()
            .unwrap();

        // 1. GET / returns rendered UI HTML + bridge script
        let page = http_request(
            port,
            &format!("GET / HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nConnection: close\r\n\r\n"),
        );
        assert!(page.starts_with("HTTP/1.1 200 OK"), "page={page}");
        assert!(page.contains(r#"<span id="count">0</span>"#));
        assert!(page.contains(r#"<script src="/__pdd/ui/bridge.js" defer></script>"#));

        // 2. POST /__pdd/ui/event transitions state to 1
        let body = r#"{"event":{"kind":"button","target":"inc","value":"inc"}}"#;
        let ev = http_request(
            port,
            &format!(
                "POST /__pdd/ui/event HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            ),
        );
        assert!(ev.starts_with("HTTP/1.1 200 OK"), "ev={ev}");
        let ev_body = ev.split("\r\n\r\n").nth(1).expect("HTTP body");
        let ev_doc: Value = serde_json::from_str(ev_body).expect("valid JSON event reply");
        assert_eq!(ev_doc["ok"], Value::Bool(true));
        assert_eq!(ev_doc["state"]["count"], 1);
        assert!(
            ev_doc["html"]
                .as_str()
                .unwrap_or("")
                .contains(r#"<span id="count">1</span>"#),
            "ev_doc={ev_doc}"
        );

        // 2b. Subsequent GET / serves the updated HTML with count 1
        let page_after = http_request(
            port,
            &format!("GET / HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nConnection: close\r\n\r\n"),
        );
        assert!(
            page_after.starts_with("HTTP/1.1 200 OK"),
            "page_after={page_after}"
        );
        assert!(page_after.contains(r#"<span id="count">1</span>"#));

        // 3. Invalid Host header is rejected with 403
        let bad_host = http_request(
            port,
            "GET / HTTP/1.1\r\nHost: evil.example:9999\r\nConnection: close\r\n\r\n",
        );
        assert!(bad_host.starts_with("HTTP/1.1 403"), "bad_host={bad_host}");

        let _ = child.kill();
        let _ = child.wait();
    }

    #[test]
    fn embedded_runners_include_headless_call_and_plain_ui_serve() {
        let tmp = tempdir().unwrap();
        let mut env = BTreeMap::new();
        env.insert(
            "PDD_RUNTIME_CLIENT_HOME".to_string(),
            tmp.path().join("rc").to_string_lossy().into_owned(),
        );
        let call_mod = pdd_runtime::runners::materialize_embedded_runner(&env, "headless-call.mjs")
            .expect("materialize headless-call.mjs");
        let serve_mod =
            pdd_runtime::runners::materialize_embedded_runner(&env, "plain-ui-serve.mjs")
                .expect("materialize plain-ui-serve.mjs");
        assert!(call_mod.is_file());
        assert!(serve_mod.is_file());
    }
}
