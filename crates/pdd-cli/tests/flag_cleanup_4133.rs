//! Flags that `pdd` refuses or parses differently (#4133): unsupported runtime-client forms
//! fail closed with exit 2 before any network call, retired `pdd run` / `pdd lint` flags are
//! unknown options before or after a prompt file, `--serve [PORT]` accepts `0` while refusing
//! leading zeros, and ordinary program arguments after a prompt file still pass through.

use pdd_cli::parse_argv;
use std::io::ErrorKind;
use std::net::TcpListener;
use std::path::Path;
use std::process::{Command, Output};
use tempfile::tempdir;

fn args(words: &[&str]) -> Vec<String> {
    words.iter().map(|w| w.to_string()).collect()
}

fn run_pdd(cwd: &Path, home: &Path, origin: &str, words: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(words)
        .current_dir(cwd)
        .env("HOME", home)
        .env("PDD_STATE_DIR", home.join("state"))
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_RUNTIME_URL", origin)
        .output()
        .unwrap()
}

#[test]
fn unsupported_and_retired_flags_exit_2_without_network() {
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let status = Command::new("git")
        .args(["init", "-q"])
        .current_dir(repo.path())
        .status()
        .unwrap();
    assert!(status.success());
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    let origin = format!("http://{}", listener.local_addr().unwrap());

    let cases: &[(&[&str], &str)] = &[
        (
            &["test", "--retry-unresolved", "20261125-100000-ab12"],
            "pdd test --reconcile <BATCH>",
        ),
        (&["test", "--retry-unresolved"], "pdd test --retry <BATCH>"),
        (&["test", "--lf", "--fresh"], "pdd test --cache-clear"),
        (
            &["test", "--lf", "--cache-clear"],
            "cannot be combined with --fresh or --cache-clear",
        ),
        (
            &["test", "calc", "--fresh", "--lf", "--json"],
            "--cache-clear",
        ),
        (
            &["run", "--agent", "codex", "."],
            "unknown option \"--agent\"",
        ),
        (&["run", ".", "--verbose"], "unknown option \"--verbose\""),
        (
            &["run", ".", "--app-map", "map.json"],
            "unknown option \"--app-map\"",
        ),
        (&["lint", "--verbose"], "unknown option \"--verbose\""),
        (
            &["run", "prompts/app.prompt.md", "--agent", "codex"],
            "unknown option \"--agent\"",
        ),
        (
            &[
                "run",
                "prompts/app.prompt.md",
                "--page",
                "--app-map",
                "map.json",
            ],
            "unknown option \"--app-map\"",
        ),
        (
            &["run", "prompts/app.prompt.md", "--serve", "070"],
            "Unsupported command or options",
        ),
        (
            &["prompts/app.prompt.md", "--agent", "codex"],
            "Unsupported command or options",
        ),
    ];
    for (words, expected) in cases {
        let out = run_pdd(repo.path(), home.path(), &origin, words);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "{words:?}: {err}");
        assert!(err.contains(expected), "{words:?}: {err}");
        assert!(out.stdout.is_empty(), "{words:?}");
    }
    match listener.accept() {
        Err(e) if e.kind() == ErrorKind::WouldBlock => {}
        other => panic!("refused flags must not reach the runtime: {other:?}"),
    }
}

#[test]
fn serve_accepts_zero_and_bare_flag_and_refuses_leading_zeros() {
    let zero = parse_argv(&args(&[".", "--serve", "0"]), |_| None).unwrap();
    assert_eq!(zero.local, "runtime-try");
    assert_eq!(zero.options["--serve"].as_str(), Some("0"));

    let top = parse_argv(&args(&[".", "--serve", "65535"]), |_| None).unwrap();
    assert_eq!(top.options["--serve"].as_str(), Some("65535"));

    let bare = parse_argv(&args(&[".", "--serve"]), |_| None).unwrap();
    assert!(bare.options["--serve"].is_flag());

    for port in ["070", "00", "65536"] {
        let err = parse_argv(&args(&[".", "--serve", port]), |_| None)
            .expect_err(&format!("--serve {port} must be refused"));
        assert_eq!(err.exit_code, 2, "--serve {port}");
    }
}

#[test]
fn trailing_retired_options_and_bad_ports_say_no_like_the_prefix_forms() {
    for argv in [
        &["run", "prompts/app.prompt.md", "--agent", "codex"][..],
        &["run", "prompts/app.prompt.md", "--app-map", "map.json"],
        &["run", "prompts/app.prompt.md", "--page", "--agent", "codex"],
        &["run", "prompts/app.prompt.md", "--serve", "070"],
        &["run", "prompts/app.prompt.md", "--serve", "65536"],
        &["run", "prompts/app.prompt.md", "--no-open", "--serve", "00"],
        &["prompts/app.prompt.md", "--app-map", "map.json"],
        &["run", "--agent", "codex", "prompts/app.prompt.md"],
        &["run", "--serve", "070", "prompts/app.prompt.md"],
    ] {
        let err =
            parse_argv(&args(argv), |_| None).expect_err(&format!("{argv:?} must be refused"));
        assert_eq!(err.exit_code, 2, "{argv:?}");
    }
}

#[test]
fn ordinary_program_arguments_after_a_prompt_file_still_pass_through() {
    let cases: &[(&[&str], &[&str])] = &[
        (
            &["run", "prompts/calc.prompt.md", "add", "1", "2"],
            &["prompts/calc.prompt.md", "add", "1", "2"],
        ),
        (
            &["run", "prompts/calc.prompt.md", "--verbose"],
            &["prompts/calc.prompt.md", "--verbose"],
        ),
        (
            &["run", "prompts/calc.prompt.md", "add", "--agent", "codex"],
            &["prompts/calc.prompt.md", "add", "--agent", "codex"],
        ),
        (
            &["run", "prompts/calc.prompt.md", "--agent", "codex", "add"],
            &["prompts/calc.prompt.md", "--agent", "codex", "add"],
        ),
        (
            &["run", "prompts/calc.prompt.md", "--", "--agent", "codex"],
            &["prompts/calc.prompt.md", "--agent", "codex"],
        ),
        (
            &["run", "prompts/calc.prompt.md", "--serve", "070", "add"],
            &["prompts/calc.prompt.md", "--serve", "070", "add"],
        ),
        (
            &["prompts/calc.prompt.md", "--tab", "4"],
            &["prompts/calc.prompt.md", "--tab", "4"],
        ),
    ];
    for (argv, operands) in cases {
        let plan =
            parse_argv(&args(argv), |_| None).unwrap_or_else(|e| panic!("{argv:?}: {}", e.message));
        assert_eq!(plan.local, "runtime-try", "{argv:?}");
        assert_eq!(plan.operands, *operands, "{argv:?}");
        assert!(plan.options.is_empty(), "{argv:?}: {:?}", plan.options);
    }

    let session = parse_argv(
        &args(&["run", "prompts/app.prompt.md", "--serve", "0", "--no-open"]),
        |_| None,
    )
    .unwrap();
    assert_eq!(session.operands, ["prompts/app.prompt.md"]);
    assert_eq!(session.options["--serve"].as_str(), Some("0"));
    assert!(session.options["--no-open"].is_flag());
}
