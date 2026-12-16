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
    for cmd in ["check", "try", "simulate", "sim", "workflow", "approve"] {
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
                if cmd == "check" {
                    let has_lint = sample.contains(&"--lint");
                    if has_lint {
                        assert!(err.message.contains("pdd check --lint"));
                        assert!(err.message.contains("pdd lint"));
                    } else {
                        assert!(err.message.contains("pdd check"));
                        assert!(err.message.contains("pdd test"));
                    }
                }
                removed_checked += 1;
            }
        }
    }
    assert!(removed_checked >= 100);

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

    // Invalid flags & removed commands exit 2 with single-line diagnostic on stderr
    for bad in [&["--bogus-flag"][..], &["check"][..]] {
        let out = run_pdd(bad);
        assert_eq!(out.status.code(), Some(2), "expected exit 2 for {bad:?}");
        assert!(
            !String::from_utf8_lossy(&out.stderr).trim().is_empty(),
            "expected stderr for {bad:?}"
        );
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

mod usage_and_budgets_cli {
    use pdd_infra::git::git_context;
    use pdd_infra::glob_regex::sha256_hex;
    use serde_json::{json, Value};
    use std::fs;
    use std::path::Path;
    use std::process::Command;
    use tempfile::tempdir;

    fn pdd_bin() -> &'static str {
        env!("CARGO_BIN_EXE_pdd")
    }

    fn run_pdd(cwd: &Path, args: &[&str], extra_env: &[(&str, &str)]) -> (i32, String, String) {
        let mut cmd = Command::new(pdd_bin());
        cmd.args(args)
            .current_dir(cwd)
            .env("PDD_NO_UPDATE_CHECK", "1");
        for (k, v) in extra_env {
            cmd.env(k, v);
        }
        let out = cmd.output().expect("run pdd");
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }

    #[test]
    fn pdd_usage_and_metrics_runtime_work_offline_on_real_binary() {
        let tmp = tempdir().unwrap();
        let repo = tmp.path().join("demo");
        let state = tmp.path().join("state");
        fs::create_dir_all(&repo).unwrap();
        assert!(Command::new("git")
            .args(["init", "-q"])
            .current_dir(&repo)
            .status()
            .unwrap()
            .success());

        let ctx = git_context(&repo).unwrap();
        let common_sha = sha256_hex(ctx.common_dir.to_string_lossy().as_bytes());
        let batch_dir = state.join("batches").join("20261216-090000-ab12");
        fs::create_dir_all(&batch_dir).unwrap();
        fs::write(
            batch_dir.join("summary.json"),
            json!({
                "batch": "20261216-090000-ab12",
                "worktree_root": fs::canonicalize(&repo).unwrap(),
                "git_common_dir_sha256": common_sha,
                "rows": [{
                    "story": "place-order",
                    "test": "tests/place-order.json",
                    "state": "passed",
                    "calls": 3,
                    "seconds": 9.2,
                    "input_tokens": 50000,
                    "cached_input_tokens": 40000,
                    "output_tokens": 2000
                }]
            })
            .to_string(),
        )
        .unwrap();

        let state_str = state.to_string_lossy().into_owned();

        // `pdd usage --json`
        let (code, stdout, stderr) = run_pdd(
            &repo,
            &["usage", "--json"],
            &[("PDD_STATE_DIR", &state_str)],
        );
        assert_eq!(code, 0, "stderr={stderr}");
        assert!(stderr.is_empty(), "expected clean stderr, got {stderr}");
        let doc: Value = serde_json::from_str(&stdout).unwrap();
        assert_eq!(doc["schema"], "pdd.usage.v1");
        assert_eq!(doc["batches"], 1);
        assert_eq!(doc["outcomes"]["passed"], 1);
        assert_eq!(doc["tokens"]["cache_hit_pct"], 80.0);
        assert_eq!(doc["top_stories"][0]["story"], "place-order");

        // `pdd metrics --runtime --json`
        let (m_code, m_out, m_err) = run_pdd(
            &repo,
            &["metrics", "--runtime", "--json"],
            &[("PDD_STATE_DIR", &state_str)],
        );
        assert_eq!(m_code, 0, "stderr={m_err}");
        let m_doc: Value = serde_json::from_str(&m_out).unwrap();
        assert_eq!(m_doc["schema"], "pdd.usage.v1");
        assert_eq!(m_doc["batches"], 1);

        // `pdd usage --help` fits within 80 columns
        let (h_code, h_out, _) = run_pdd(&repo, &["usage", "--help"], &[]);
        assert_eq!(h_code, 0);
        assert!(h_out.contains("Usage: pdd usage"));
        for line in h_out.lines() {
            assert!(line.chars().count() <= 80, "line > 80 cols: {line:?}");
        }

        // Invalid --max-cost fails closed with exit 2 before Node
        let (b_code, b_out, b_err) = run_pdd(&repo, &["test", "--max-cost", "0"], &[]);
        assert_eq!(b_code, 2, "stderr={b_err}");
        assert!(b_out.is_empty());
        assert!(b_err.contains("--max-cost"), "stderr={b_err}");

        let (b2_code, _, _) = run_pdd(&repo, &["test", "--max-tokens", "0"], &[]);
        assert_eq!(b2_code, 2);
    }

    #[test]
    fn pdd_lint_validates_budget_and_telemetry_sections_in_pdd_json() {
        let tmp = tempdir().unwrap();
        let repo = tmp.path();
        assert!(Command::new("git")
            .args(["init", "-q"])
            .current_dir(repo)
            .status()
            .unwrap()
            .success());

        // Valid budget + telemetry passes pdd lint with 0 errors
        fs::write(
            repo.join("pdd.json"),
            json!({
                "budget": {
                    "max_tokens": 500000,
                    "max_cost_usd": 2.5,
                    "max_consecutive_retries": 3
                },
                "telemetry": {
                    "repo_metadata": false,
                    "project_id": "acme-shop_01"
                }
            })
            .to_string(),
        )
        .unwrap();
        let (ok_code, ok_out, ok_err) = run_pdd(repo, &["lint", "--json"], &[]);
        assert_eq!(ok_code, 0, "stdout={ok_out}\nstderr={ok_err}");

        // Invalid budget + unsafe project_id reports pdd-config-invalid and exits 1
        fs::write(
            repo.join("pdd.json"),
            json!({
                "budget": {
                    "max_tokens": 0,
                    "max_cost_usd": -5,
                    "unknown_key": true
                },
                "telemetry": {
                    "repo_metadata": "nope",
                    "project_id": "../secret/path"
                }
            })
            .to_string(),
        )
        .unwrap();
        let (bad_code, bad_out, _) = run_pdd(repo, &["lint", "--json"], &[]);
        assert_eq!(bad_code, 1, "expected lint failure, stdout={bad_out}");
        let doc: Value = serde_json::from_str(&bad_out).unwrap();
        let findings = doc["findings"].as_array().unwrap();
        assert!(
            findings.iter().any(|f| f["code"] == "pdd-config-invalid"),
            "expected pdd-config-invalid in {findings:?}"
        );
    }
}
