#![cfg(unix)]

use serde_json::{json, Value};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::process::{Command, Output};
use tempfile::tempdir;

fn script(dir: &std::path::Path, name: &str, body: &str) {
    let path = dir.join(name);
    fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o700)).unwrap();
}

fn expect(output: Output, code: i32, stdout: &str) {
    assert_eq!(output.status.code(), Some(code), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(output.stdout, stdout.as_bytes());
}

#[test]
fn claude_json_preserves_stdout_by_default_and_reports_effort_when_opted_in() {
    let home = tempdir().unwrap();
    let settings_file = home.path().join("user-settings.json");
    fs::write(&settings_file, r#"{"effortLevel":"high"}"#).unwrap();
    script(
        home.path(),
        "claude",
        "printf '%s' \"$STUB_STDOUT\"; printf 'diagnostic\\n' >&2; exit 17",
    );
    let run = |args: &[&str], overrides: &[(&str, &str)], body: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_pdd-claude"))
            .args(args)
            .current_dir(home.path())
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", home.path())
            .env("PDD_CLAUDE_AUTO_FAIL_OPEN", "1")
            .env("STUB_STDOUT", body)
            .envs(overrides.iter().copied())
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(17), "{output:?}");
        assert_eq!(output.stderr, b"diagnostic\n");
        output.stdout
    };

    let input = "{ \"result\":\"ok\", \"count\":9007199254740993 }\n";
    let args = ["-p", "hi", "--effort", "max", "--output-format", "json"];

    // By default (without PDD_CLAUDE_INJECT_EFFORT_JSON=1), stdout is preserved byte-for-byte.
    assert_eq!(run(&args, &[], input), input.as_bytes());

    // With explicit opt-in PDD_CLAUDE_INJECT_EFFORT_JSON=1 on -p/--print json runs, effort provenance is injected.
    let output = run(&args, &[("PDD_CLAUDE_INJECT_EFFORT_JSON", "1")], input);
    let mut data: Value = serde_json::from_slice(&output).unwrap();
    assert_eq!(
        data.as_object_mut().unwrap().remove("pdd_effort"),
        Some(json!({ "requested_effort": "max", "source": "flag" }))
    );
    assert_eq!(data, serde_json::from_str::<Value>(input).unwrap());
    assert!(output.starts_with(input.trim_end().trim_end_matches('}').as_bytes()));

    let settings_file_arg = settings_file.to_str().unwrap();
    for (args, env, expected) in [
        (
            vec![
                "-p",
                "hi",
                "--output-format=json",
                "--effort=low",
                "--effort=max",
            ],
            vec![
                ("PDD_CLAUDE_INJECT_EFFORT_JSON", "1"),
                ("CLAUDE_CODE_EFFORT_LEVEL", "high"),
            ],
            Some(("max", "flag")),
        ),
        (
            vec!["-p", "hi", "--output-format=json", "--", "--effort", "max"],
            vec![
                ("PDD_CLAUDE_INJECT_EFFORT_JSON", "1"),
                ("CLAUDE_CODE_EFFORT_LEVEL", "high"),
            ],
            Some(("high", "environment")),
        ),
        (
            vec![
                "-p",
                "hi",
                "--output-format=json",
                "--settings",
                r#"{"effortLevel":"medium"}"#,
            ],
            vec![("PDD_CLAUDE_INJECT_EFFORT_JSON", "1")],
            Some(("medium", "settings")),
        ),
        (
            vec![
                "-p",
                "hi",
                "--output-format=json",
                "--settings",
                settings_file_arg,
            ],
            vec![("PDD_CLAUDE_INJECT_EFFORT_JSON", "1")],
            Some(("high", "settings")),
        ),
        (
            vec!["--output-format=json", "--effort=max"],
            vec![("PDD_CLAUDE_INJECT_EFFORT_JSON", "1")],
            None,
        ),
        (
            vec![
                "-p",
                "hi",
                "--output-format=json",
                "--system-prompt",
                "--effort=max",
            ],
            vec![("PDD_CLAUDE_INJECT_EFFORT_JSON", "1")],
            None,
        ),
        (
            vec!["-p", "hi", "--output-format=stream-json", "--effort=max"],
            vec![("PDD_CLAUDE_INJECT_EFFORT_JSON", "1")],
            None,
        ),
        (
            args.to_vec(),
            vec![
                ("PDD_CLAUDE_INJECT_EFFORT_JSON", "1"),
                ("PDD_CLAUDE_PRESERVE_JSON", "1"),
            ],
            None,
        ),
    ] {
        let out = run(&args, &env, input);
        if let Some((level, source)) = expected {
            let value: Value = serde_json::from_slice(&out).unwrap();
            assert_eq!(
                value["pdd_effort"],
                json!({"requested_effort": level, "source": source})
            );
        } else {
            assert_eq!(out, input.as_bytes());
        }
    }
    for body in [
        "[1,2]\n",
        "plain error\n",
        "{\"pdd_effort\":null}\n",
        "{} {}\n",
    ] {
        assert_eq!(
            run(&args, &[("PDD_CLAUDE_INJECT_EFFORT_JSON", "1")], body),
            body.as_bytes()
        );
    }
}

#[test]
fn leased_claude_forwards_effort_and_releases_the_lease() {
    let home = tempdir().unwrap();
    let root = home.path();
    let server = super::MockWrapperServer::start(vec![json!({
        "account_id": "fixture",
        "label": "fixture",
        "provider": "claude",
        "state": "ready"
    })]);
    script(
        root,
        "claude",
        r#"test "$1" = --settings && test -f "$2" || exit 20
shift 2
test "$*" = '--effort max --output-format json -p hi' || exit 21
printf '{"result":"ok"}\n'"#,
    );
    let mut env = super::base_wrapper_env(root, &root.join("state"), &server.origin);
    env.insert("PATH".into(), root.display().to_string());

    // By default, leased -p mode emits stock JSON untouched and keeps the shared lease warm
    // for the 120s idle grace window so the immediate next -p run reuses it without churn.
    let preserved = Command::new(env!("CARGO_BIN_EXE_pdd-claude"))
        .args(["--effort", "max", "--output-format", "json", "-p", "hi"])
        .current_dir(root)
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    expect(preserved, 0, "{\"result\":\"ok\"}\n");
    assert!(server.state.lock().unwrap().released_leases.is_empty());

    // With explicit opt-in PDD_CLAUDE_INJECT_EFFORT_JSON=1, leased mode injects pdd_effort
    // while reusing the warm shared lease from the prior -p run.
    let mut opt_in_env = env.clone();
    opt_in_env.insert("PDD_CLAUDE_INJECT_EFFORT_JSON".into(), "1".into());
    let output = Command::new(env!("CARGO_BIN_EXE_pdd-claude"))
        .args(["--effort", "max", "--output-format", "json", "-p", "hi"])
        .current_dir(root)
        .env_clear()
        .envs(&opt_in_env)
        .output()
        .unwrap();
    expect(
        output,
        0,
        "{\"result\":\"ok\",\"pdd_effort\":{\"requested_effort\":\"max\",\"source\":\"flag\"}}\n",
    );
    // Explicit logout revokes the shared warm lease on Cloud.
    let logout = Command::new(env!("CARGO_BIN_EXE_pdd-claude"))
        .arg("logout")
        .current_dir(root)
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(logout.status.code(), Some(0));
    assert_eq!(server.state.lock().unwrap().released_leases, ["lse_1"]);
}
