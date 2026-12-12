//! Flags that `pdd` refuses or parses differently (#4133): unsupported runtime-client forms
//! fail closed with exit 2 before any network call, retired `pdd run` / `pdd lint` flags are
//! unknown options, and `--serve [PORT]` accepts `0` while refusing leading zeros.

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
