//! Integration tests for #4265: Try `--max-calls` accepts 1..10000 across --serve, --cli, --page,
//! --call, and direct runs, forwards --auto-rollover on --serve, rejects >10000/0/invalid locally,
//! and leaves Check (`pdd test`) and `pdd lint --remote` capped at 1..1000.

use pdd_cli::parser::parse_argv;
use pdd_cli::{run_cli, RunCliOptions};
use std::collections::BTreeMap;

fn words(slice: &[&str]) -> Vec<String> {
    slice.iter().map(|s| (*s).to_string()).collect()
}

#[test]
fn try_modes_accept_1_to_10000_and_reject_out_of_range() {
    for mode in ["--serve", "--cli", "--page"] {
        for ok_val in ["1", "1000", "1001", "2000", "5000", "10000"] {
            let argv = words(&[".", mode, "--max-calls", ok_val, "--no-open", "--help"]);
            let parsed = parse_argv(&argv, |_| None);
            assert!(
                parsed.is_ok(),
                "expected `{}` to parse cleanly, got {:?}",
                argv.join(" "),
                parsed
            );
        }
        for bad_val in ["0", "-1", "10001", "abc"] {
            let argv = words(&[".", mode, "--max-calls", bad_val, "--no-open", "--help"]);
            let err = parse_argv(&argv, |_| None)
                .expect_err(&format!("expected `{}` to fail locally", argv.join(" ")));
            assert_eq!(err.exit_code, 2, "expected exit 2 for {bad_val}");
            assert!(
                err.message.contains("1..10000"),
                "expected 1..10000 range in error for {bad_val}, got: {}",
                err.message
            );
        }
    }
}

#[test]
fn check_and_lint_keep_1000_ceiling_unchanged() {
    assert!(parse_argv(&words(&["test", "--max-calls", "1000", "--help"]), |_| None).is_ok());
    let err = parse_argv(&words(&["test", "--max-calls", "1001", "--help"]), |_| None)
        .expect_err("pdd test --max-calls 1001 must still fail");
    assert_eq!(err.exit_code, 2);
    assert!(err.message.contains("1..1000"), "got: {}", err.message);

    assert!(parse_argv(
        &words(&["lint", "--remote", "--max-calls", "1000", "--help"]),
        |_| None
    )
    .is_ok());
    let lint_err = parse_argv(
        &words(&["lint", "--remote", "--max-calls", "1001", "--help"]),
        |_| None,
    )
    .expect_err("pdd lint --remote --max-calls 1001 must still fail");
    assert_eq!(lint_err.exit_code, 2);
    assert!(
        lint_err.message.contains("1..1000"),
        "got: {}",
        lint_err.message
    );
}

#[test]
fn auto_rollover_parses_with_serve_and_rejects_without_serve() {
    let parsed = parse_argv(
        &words(&[
            ".",
            "--serve",
            "0",
            "--max-calls",
            "2000",
            "--auto-rollover",
            "--no-open",
        ]),
        |_| None,
    )
    .expect("serve with --max-calls 2000 and --auto-rollover should parse");
    assert!(parsed.options.contains_key("--auto-rollover"));

    let tmp = tempfile::tempdir().unwrap();
    let mut env = BTreeMap::new();
    env.insert(
        "HOME".to_string(),
        tmp.path().to_string_lossy().into_owned(),
    );
    let code = run_cli(
        &words(&[".", "--auto-rollover", "--no-open"]),
        &RunCliOptions {
            cwd: tmp.path(),
            env: &env,
            package_root: None,
            current_bin: None,
            stdin_is_tty: false,
            stdout_is_tty: false,
            stderr_is_tty: false,
        },
    );
    assert_eq!(
        code, 2,
        "--auto-rollover without --serve must exit 2 locally"
    );
}

#[test]
fn call_rejects_auto_rollover_plain_and_json() {
    let dir = tempfile::tempdir().unwrap();
    let mut env = std::collections::BTreeMap::new();
    env.insert(
        "HOME".to_string(),
        dir.path().to_string_lossy().into_owned(),
    );
    let opts = pdd_cli::dispatch::RunCliOptions {
        cwd: dir.path(),
        env: &env,
        package_root: None,
        current_bin: None,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stderr_is_tty: false,
    };
    let plain = pdd_cli::dispatch::run_cli(
        &[
            "prompts/echo.prompt.md".to_string(),
            "--call".to_string(),
            "echo".to_string(),
            "--auto-rollover".to_string(),
        ],
        &opts,
    );
    assert_eq!(plain, 2, "--call --auto-rollover must exit 2");
    let json = pdd_cli::dispatch::run_cli(
        &[
            "prompts/echo.prompt.md".to_string(),
            "--call".to_string(),
            "echo".to_string(),
            "--auto-rollover".to_string(),
            "--json".to_string(),
        ],
        &opts,
    );
    assert_eq!(json, 2, "--call --auto-rollover --json must exit 2");
}
